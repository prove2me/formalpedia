-- Prove2me | solution 1 for syracuse_affine_block_diversity
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-12T08:24:52.714682+00:00
-- url     : https://prove2.me/submissions/1e5c6988-a447-4eb0-b585-6f49ff0123a8

import Mathlib
import Theorems.hex_fc.hex_e8.Thm_SubspaceTheorem_p_adic_subspace_theorem

/-!
# Representatives of a finite list of labels
-/

set_option autoImplicit false

namespace SyracuseVocab

/-- Every label in a bounded collection can be read at a chosen index. -/
theorem representatives {α : Type} [DecidableEq α] (d N : ℕ) (hN : 0 < N) (f : ℕ → α)
    (hcard : ((Finset.range N).image f).card ≤ d) :
    ∃ tag : ℕ → Fin d, ∃ rep : Fin d → Fin N, ∀ i, i < N → f (rep (tag i)).val = f i := by
  classical
  let words := (Finset.range N).image f
  have hcard' : Fintype.card words ≤ Fintype.card (Fin d) := by
    simpa only [Fintype.card_coe, Fintype.card_fin] using hcard
  obtain ⟨embed⟩ := Function.Embedding.nonempty_of_card_le hcard'
  let tag (j : Fin N) : words := ⟨f j.val,
    Finset.mem_image_of_mem _ (Finset.mem_range.mpr j.isLt)⟩
  let label (j : Fin N) : Fin d := embed (tag j)
  let tagAt (j : ℕ) : Fin d := if hj : j < N then label ⟨j,hj⟩ else label ⟨0,hN⟩
  let rep (a : Fin d) : Fin N :=
    if h : ∃ j : Fin N, label j = a then Classical.choose h else ⟨0,hN⟩
  have hrep (j : Fin N) : label (rep (label j)) = label j := by
    have he : ∃ k : Fin N, label k = label j := ⟨j, rfl⟩
    dsimp only [rep]
    rw [dif_pos he]
    exact Classical.choose_spec he
  refine ⟨tagAt,rep,fun i hi => ?_⟩
  let j : Fin N := ⟨i,hi⟩
  rw [show tagAt i = label j from dif_pos hi]
  exact congrArg (fun a : words => a.val) (embed.injective (hrep j))

end SyracuseVocab

/-!
# A lap of the reduced numerator orbit

The reference cut is any cut with the common small height bound.
Only periodically indexed positive exponents and integer rows enter
the finite estimates.
-/

set_option autoImplicit false

namespace SyracuseRotation

/-- Exact positive rows over a single lap, extended periodically. -/
structure Cycle where
  /-- The period of the word. -/
  p : ℕ
  /-- Positive additive term in the rows. -/
  K : ℕ
  /-- A height bound in bits for the reference cut. -/
  B : ℕ
  /-- Periodic letters. -/
  e : ℕ → ℕ
  /-- Periodic numerators. -/
  X : ℕ → ℕ
  /-- Nonempty lap. -/
  hp : 0 < p
  /-- Positive denominator. -/
  hK : 0 < K
  /-- All exponents are positive. -/
  he : ∀ i, 0 < e i
  /-- Positive numerators. -/
  hx : ∀ i, 0 < X i
  /-- All numerators have the same odd parity. -/
  hodd : ∀ i, X i % 2 ≠ 0
  /-- Periodicity of the exponents. -/
  ep : ∀ i, e (i+p) = e i
  /-- Periodicity of the numerators. -/
  xp : ∀ i, X (i+p) = X i
  /-- Low reference cut. -/
  hlow : X 0 + K ≤ 2^B
  /-- Exact one-row relation. -/
  row : ∀ i, 2^e i * X (i+1) = 3 * X i + K
  /-- Distinctness of numerators at a proper lag. -/
  hneq : ∀ i t, 0 < t → t < p → X i ≠ X (i+t)

namespace Cycle

/-- Changed sources over one lap. -/
def changes (C : Cycle) (t : ℕ) : Finset ℕ :=
  (Finset.range C.p).filter fun i => C.e i ≠ C.e (i+t)

/-- Number of changed letters under a translation. -/
def d (C : Cycle) (t : ℕ) : ℕ := (C.changes t).card

/-- Letter sum of the specified cyclic interval. -/
def clock (C : Cycle) (a L : ℕ) : ℕ :=
  ∑ i ∈ Finset.range L, C.e (a+i)

/-- Order of a translation of the positions. -/
def order (C : Cycle) (t : ℕ) : ℕ := C.p / Nat.gcd t C.p

end Cycle
end SyracuseRotation

/-!
# Data of successive returns of a rotation

The early convergents may be omitted. The positive error is the unit
of length and the ratio records the size of the preceding error.
-/

set_option autoImplicit false

namespace SyracuseRotation

/-- No nonzero multiple of this phase is an integer. -/
def aperiodic (α : ℝ) : Prop :=
  ∀ m l : ℤ, m ≠ 0 → (m : ℝ)*α ≠ l

/-- Consecutive signed convergents, indexed after the initial exceptional terms. -/
structure Returns (α : ℝ) where
  /-- Denominator. -/
  q : ℕ → ℤ
  /-- Numerator. -/
  p : ℕ → ℤ
  /-- Alternating sign. -/
  s : ℕ → ℤ
  /-- Absolute error. -/
  e : ℕ → ℝ
  /-- Ratio of previous to current error. -/
  r : ℕ → ℝ
  /-- Partial quotient. -/
  k : ℕ → ℕ
  /-- Positive denominators. -/
  hq : ∀ n, 0 < q n
  /-- Positive partial quotients. -/
  hk : ∀ n, 1 ≤ k n
  /-- The remaining term in the denominator recursion is positive. -/
  hQ : ∀ n, (k n : ℤ)*q n < q (n+1)
  /-- Allowed signs. -/
  hs : ∀ n, s n = 1 ∨ s n = -1
  /-- Errors alternate in sign. -/
  hflip : ∀ n, s (n+1) = -s n
  /-- Unimodularity. -/
  hdet : ∀ n, q n*p (n+1)-q (n+1)*p n = 1 ∨ q n*p (n+1)-q (n+1)*p n = -1
  /-- A signed integer approximation. -/
  heq : ∀ n, (q n : ℝ)*α-p n = (s n : ℝ)*e n
  /-- Positive errors. -/
  he : ∀ n, 0 < e n
  /-- The previous error exceeds the current one. -/
  hr : ∀ n, 1 < r n
  /-- Euclidean recursion for consecutive errors. -/
  hfold : ∀ n, r n * e n = (k n : ℝ)*e n + e (n+1)
  /-- The previous error at the next scale. -/
  hnext : ∀ n, r (n+1) * e (n+1) = e n
  /-- Smaller multiples cannot return inside the previous error. -/
  hbest : ∀ n (m l : ℤ), 0 < m → m < q n → r n * e n ≤ |(m : ℝ)*α-l|
  /-- The limiting width vanishes. -/
  hzero : Filter.Tendsto e Filter.atTop (nhds 0)
  /-- The denominators diverge. -/
  hinf : Filter.Tendsto q Filter.atTop Filter.atTop

/-- Signed comparison indices. The right endpoint is excluded for either sign. -/
def inBlock {α : ℝ} (T : Returns α) (n : ℕ) (j : ℤ) : Prop :=
  (T.s n = 1 ∧ 0 ≤ j ∧ j < T.q n) ∨
  (T.s n = -1 ∧ -T.q n ≤ j ∧ j < 0)

/-- A phase contributes an interior candidate at this rescaled position. -/
def visible {α : ℝ} (T : Returns α) (n : ℕ) (β x : ℝ) : Prop :=
  0 < x ∧ x < T.r n ∧ ∃ j l : ℤ, inBlock T n j ∧
    x * T.e n = β - (j : ℝ)*α - l

end SyracuseRotation

/-!
# Families of cyclic comparisons with a small initial height

A free ultrafilter fixes the limits of finitely many normalized quantities
at once. All inequalities in the individual laps are ordinary natural
number inequalities.
-/

set_option autoImplicit false

namespace SyracuseRotation

open Filter

/-- A single free ultrafilter used throughout the comparison. -/
noncomputable def tail : Ultrafilter ℕ := Ultrafilter.of atTop

/-- The filter of the chosen comparison sequence. -/
noncomputable abbrev along : Filter ℕ := tail

/-- Every ordinary tail condition holds along the comparison. -/
theorem along_le : along ≤ atTop := Ultrafilter.of_le _

/-- A finite disjunction valid along the comparison has a persistent witness. -/
theorem stable_choice {ι : Type} [Finite ι] (P : ℕ → ι → Prop)
    (h : ∀ᶠ n in along, ∃ i, P n i) : ∃ i, ∀ᶠ n in along, P n i := by
  by_contra hneg
  have hn : ∀ i, ∀ᶠ n in along, ¬ P n i :=
    fun i => Ultrafilter.eventually_not.mpr (fun hi => hneg ⟨i, hi⟩)
  obtain ⟨n, ⟨i, hi⟩, hh⟩ := (h.and (Filter.eventually_all.mpr hn)).exists
  exact hh i hi

/-- A bounded real sequence has a limit along the comparison. -/
theorem along_limit (f : ℕ → ℝ) (a b : ℝ) (hf : ∀ᶠ n in along, a ≤ f n ∧ f n ≤ b) :
    ∃ x ∈ Set.Icc a b, Tendsto f along (nhds x) := by
  obtain ⟨x, hx, h⟩ := (isCompact_Icc (a := a) (b := b)).ultrafilter_le_nhds'
    (tail.map f) hf
  exact ⟨x, hx, h⟩

/-- Integer differences persist on taking real limits. -/
theorem integer_limit {f : ℕ → ℝ} {x : ℝ} (ht : Tendsto f along (nhds x))
    (hf : ∀ᶠ i in along, ∃ l : ℤ, f i = l) : ∃ l : ℤ, x = l := by
  by_contra h
  have hl : (⌊x⌋ : ℝ) < x :=
    lt_of_le_of_ne (Int.floor_le x) (fun h' => h ⟨_, h'.symm⟩)
  have hm := (tendsto_order.mp ht).1 (⌊x⌋ : ℝ) hl
  have hn := (tendsto_order.mp ht).2 _ (Int.lt_floor_add_one x)
  obtain ⟨i, ⟨l, he⟩, hlo, hhi⟩ := (hf.and (hm.and hn)).exists
  rw [he] at hlo hhi
  have h₁ : ⌊x⌋ < l := by exact_mod_cast hlo
  have h₂ : l < ⌊x⌋ + 1 := by exact_mod_cast hhi
  omega

/-- A natural number expressed in units of the period. -/
noncomputable def Cycle.frac (C : Cycle) (i : ℕ) : ℝ := (i : ℝ) / C.p

/-- Additivity in the numerator of a normalized quantity. -/
theorem Cycle.frac_add (C : Cycle) (i j : ℕ) :
    C.frac (i+j) = C.frac i + C.frac j := by
  simp only [frac, Nat.cast_add, add_div]

/-- Multiplication by a natural coefficient before normalization. -/
theorem Cycle.frac_mul (C : Cycle) (i j : ℕ) :
    C.frac (i*j) = (i : ℝ) * C.frac j := by
  simp only [frac, Nat.cast_mul, mul_div_assoc]

/-- A normalized quantity is nonnegative. -/
theorem Cycle.frac_nonneg (C : Cycle) (i : ℕ) : 0 ≤ C.frac i := by
  unfold frac
  positivity

/-- The entire period has normalized size one. -/
theorem Cycle.frac_period (C : Cycle) : C.frac C.p = 1 :=
  div_self (by exact_mod_cast C.hp.ne' : (C.p : ℝ) ≠ 0)

/-- Strict order is preserved by normalization. -/
theorem Cycle.frac_lt (C : Cycle) {i j : ℕ} : C.frac i < C.frac j ↔ i < j := by
  unfold frac
  rw [div_lt_div_iff_of_pos_right (by exact_mod_cast C.hp : (0 : ℝ) < C.p)]
  exact Nat.cast_lt

/-- Weak order is preserved by normalization. -/
theorem Cycle.frac_le (C : Cycle) {i j : ℕ} : C.frac i ≤ C.frac j ↔ i ≤ j :=
  le_iff_le_iff_lt_iff_lt.mpr C.frac_lt

/-- Finitely many changed sources and their limiting phases and letters. -/
structure Family (d : ℕ) where
  /-- The laps. -/
  C : ℕ → Cycle
  /-- The proper shifts. -/
  t : ℕ → ℕ
  /-- Positions of the changed sources in one lap. -/
  b : ℕ → Fin d → ℕ
  /-- Limiting shift. -/
  α : ℝ
  /-- Limiting source positions. -/
  β : Fin d → ℝ
  /-- Limiting exponents at these positions. -/
  w : Fin d → ℝ
  /-- At most five labels. -/
  hd : d ≤ 5
  /-- Periods diverge. -/
  hp : Tendsto (fun i => (C i).p) along atTop
  /-- The height budget divided by the period goes to zero. -/
  hB : Tendsto (fun i => (C i).frac (C i).B) along (nhds 0)
  /-- Use the minimum as the initial state. -/
  hmin : ∀ i j, (C i).X 0 ≤ (C i).X j
  /-- Proper translation of each word. -/
  ht : ∀ i, 0 < t i ∧ t i < (C i).p
  /-- A uniform disagreement bound. -/
  hcount : ∀ i, (C i).d (t i) ≤ d
  /-- Labels cover all disagreements on one lap. -/
  hlist : ∀ i z, z < (C i).p → (C i).e z ≠ (C i).e (z+t i) → ∃ j, b i j = z
  /-- The labels are lap indices. -/
  hb : ∀ i j, b i j < (C i).p
  /-- Every fixed positive multiple is eventually a proper shift. -/
  horder : Tendsto (fun i => (C i).order (t i)) along atTop
  /-- The coarse cyclic lag estimate at all proper shifts. -/
  hlag : ∀ i s, 0 < s → s < (C i).p →
    (C i).p ≤ 2^((C i).d s) * ((C i).B + min s ((C i).p-s))
  /-- The positive-mass estimate at the chosen shift. -/
  hlarge : ∀ i M, (∀ z < (C i).p, (C i).e z ≤ M) →
    (C i).p ≤ 32 * ((C i).B + 5*M)
  /-- The shift phase converges. -/
  htend : Tendsto (fun i => (C i).frac (t i)) along (nhds α)
  /-- The changed positions converge. -/
  hpos : ∀ j, Tendsto (fun i => (C i).frac (b i j)) along (nhds (β j))
  /-- The normalized letters at the changed positions converge. -/
  hmass : ∀ j, Tendsto (fun i => (C i).frac ((C i).e (b i j))) along (nhds (w j))

/-- A point of the rotation orbit of the origin. -/
def anchored (α β : ℝ) : Prop := ∃ h l : ℤ, β = (h : ℝ)*α+l

end SyracuseRotation

/-!
# Dimensions of dyadic monomial spaces

The clock exponents are sequences. No independence of the clocks
is needed. All dimensions are taken over the rationals.
-/

set_option autoImplicit false

namespace SyracuseQuotient

open Filter SyracuseRotation Module Submodule

noncomputable section

/-- Sequence germs over the comparison filter. -/
abbrev Scalar := Germ along ℚ

/-- Pointwise operations followed by passage to the comparison filter. -/
def sample : (ℕ → ℚ) →+* Scalar := Germ.coeRingHom along

/-- A positive or zero integer sequence viewed as a rational germ. -/
def natSeq (x : ℕ → ℕ) : Scalar := sample fun n => (x n : ℚ)

/-- A signed integer sequence viewed as a rational germ. -/
def intSeq (z : ℕ → ℤ) : Scalar := sample fun n => (z n : ℚ)

/-- Products of integer sequences give products of germs. -/
theorem natSeq_mul (x y : ℕ → ℕ) :
    natSeq (fun n => x n * y n) = natSeq x * natSeq y := by
  unfold natSeq
  rw [← map_mul]
  congr 1
  ext n
  simp

/-- Addition of integer sequences gives addition of germs. -/
theorem natSeq_add (x y : ℕ → ℕ) :
    natSeq (fun n => x n + y n) = natSeq x + natSeq y := by
  unfold natSeq
  rw [← map_add]
  congr 1
  ext n
  simp

/-- Pointwise distinct sequences give different germs. -/
theorem natSeq_ne {x y : ℕ → ℕ} (h : ∀ n, x n ≠ y n) : natSeq x ≠ natSeq y := by
  intro he
  have hh : ∀ᶠ n in along, (x n : ℚ) = (y n : ℚ) := Germ.coe_eq.mp he
  obtain ⟨n, hn⟩ := hh.exists
  exact h n (by exact_mod_cast hn)

/-- Multiplicities of the dyadic generators in a box of radius q. -/
abbrev Powers (ι : Type) (q : ℕ) := ι → Fin (q+1)

variable {ι : Type} [Fintype ι] (g : ι → ℕ → ℕ) {q Q : ℕ}

/-- Exponent of a monomial in the dyadic clocks. -/
def degree (e : Powers ι q) (n : ℕ) := ∑ j, (e j : ℕ) * g j n

/-- The corresponding power of two in the comparison field. -/
def mono (e : Powers ι q) : Scalar := natSeq fun n => 2 ^ degree g e n

/-- All dyadic translates of bounded multiplicity, followed by linear span. -/
def box (q : ℕ) : Submodule ℚ Scalar :=
  span ℚ (Set.range fun e : Powers ι q => mono g e)

/-- The box is spanned by a finite list of translates. -/
instance box_finite (q : ℕ) : FiniteDimensional ℚ (box g q) := by
  classical
  exact Module.Finite.span_of_finite ℚ (Set.finite_range _)

/-- Dimension of the space of translates. -/
def dimBox (q : ℕ) : ℕ := finrank ℚ (box g q)

/-- The unit belongs to every box. -/
theorem one_mem_box (q : ℕ) : (1 : Scalar) ∈ box g q := by
  refine subset_span ⟨fun _ => 0, ?_⟩
  unfold mono natSeq
  simp only [degree, Fin.val_zero, zero_mul, Finset.sum_const_zero, pow_zero, Nat.cast_one]
  exact map_one sample

/-- A box has positive rational dimension. -/
theorem dimBox_pos (q : ℕ) : 0 < dimBox g q := by
  have hn : box g q ≠ ⊥ := by
    intro he
    have h := one_mem_box g q
    rw [he, Submodule.mem_bot] at h
    exact one_ne_zero h
  exact Nat.pos_of_ne_zero fun h => hn (Submodule.finrank_eq_zero.mp h)

/-- Counting multiplicities gives a polynomial dimension bound. -/
theorem dimBox_le (q : ℕ) : dimBox g q ≤ (q+1) ^ Fintype.card ι := by
  classical
  have h : dimBox g q ≤ Fintype.card (Powers ι q) :=
    finrank_range_le_card (R := ℚ) (fun e : Powers ι q => mono g e)
  simpa only [Powers, Fintype.card_fun, Fintype.card_fin] using h

/-- A monomial stays available at all larger radii. -/
theorem mono_lift (e : Powers ι q) (h : q ≤ Q) :
    ∃ e' : Powers ι Q, mono g e' = mono g e := by
  exact ⟨fun j => (e j).castLE (Nat.succ_le_succ h), rfl⟩

/-- Multiplying by one clock costs one extra unit of radius. -/
theorem mono_mul (e : Powers ι q) (i : ι) (h : q < Q) :
    ∃ e' : Powers ι Q, mono g e' = mono g e * natSeq (fun n => 2 ^ g i n) := by
  classical
  let e' : Powers ι Q := fun j =>
    ⟨(e j : ℕ) + if j = i then 1 else 0, by have := (e j).isLt; split <;> omega⟩
  refine ⟨e', ?_⟩
  unfold mono
  rw [← natSeq_mul]
  congr 1
  ext n
  have he : degree g e' n = degree g e n + g i n := by
    simp [degree, e', add_mul, Finset.sum_add_distrib, ite_mul]
  rw [he, pow_add]

/-- Monomial heights are uniformly bounded when each clock is bounded. -/
theorem degree_le (e : Powers ι q) (n c : ℕ) (hc : ∀ i, g i n ≤ c) :
    degree g e n ≤ Fintype.card ι * (q * c) := by
  calc
    _ ≤ ∑ _ : ι, q * c :=
      Finset.sum_le_sum fun i _ => Nat.mul_le_mul (Nat.le_of_lt_succ (e i).isLt) (hc i)
    _ = _ := by simp

/-- A nonzero germ preserves the dimension of a box under multiplication. -/
theorem dimBox_mul (q : ℕ) {x : Scalar} (hx : x ≠ 0) :
    finrank ℚ (span ℚ (Set.range fun e : Powers ι q => x * mono g e)) = dimBox g q := by
  let f := LinearMap.mulLeft ℚ x
  have hf : Function.Injective f := fun _ _ h => mul_left_cancel₀ hx h
  have h := ((box g q).equivMapOfInjective f hf).finrank_eq
  unfold box at h
  rw [map_span, ← Set.range_comp] at h
  exact h.symm

/-- Polynomial growth forces a small relative jump at some radius. -/
private theorem short_step (d : ℕ → ℕ) (a r : ℕ)
    (h0 : 0 < d 0) (hd : ∀ n, d n ≤ (n+1)^a) :
    ∃ k, 6 * d (k+r) ≤ 7 * d k := by
  let ρ : ℝ := 7 / 6
  have hr : 1 < ρ := by norm_num [ρ]
  have hr0 : 0 < ρ := zero_lt_one.trans hr
  by_contra! hn
  have hpow (n : ℕ) : ρ^n ≤ (d (n*r) : ℝ) := by
    induction n with
    | zero =>
      rw [pow_zero, zero_mul]
      exact_mod_cast h0
    | succ n ih =>
      rw [pow_succ', Nat.succ_mul]
      have hh : 7 * (d (n*r) : ℝ) < 6 * (d (n*r+r) : ℝ) := by
        exact_mod_cast hn (n*r)
      apply (mul_le_mul_of_nonneg_left ih hr0.le).trans
      unfold ρ
      linarith
  let C := ((r : ℝ) + 1)^a
  have hC : 0 < C := by unfold C; positivity
  have ht := tendsto_pow_const_div_const_pow_of_one_lt a hr
  obtain ⟨n, hnear⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp ht).2 (1 / (C*ρ)) (by positivity))
  have hsmall : (((n+1 : ℕ) : ℝ)^a)*C < ρ^n := by
    have h := (div_lt_div_iff₀ (pow_pos hr0 _) (mul_pos hC hr0)).mp
      (hnear (n+1) (Nat.le_succ n))
    rwa [← mul_assoc, one_mul, pow_succ, mul_lt_mul_iff_left₀ hr0] at h
  have hbound : d (n*r) ≤ (n+1)^a * (r+1)^a :=
    (hd _).trans (by rw [← mul_pow]; exact Nat.pow_le_pow_left (by nlinarith) _)
  have hle : (d (n*r) : ℝ) ≤ (((n+1 : ℕ) : ℝ)^a)*C := by
    unfold C
    exact_mod_cast hbound
  exact (not_lt_of_ge ((hpow n).trans hle)) hsmall

/-- There is a radius with at most one sixth relative expansion over r steps. -/
theorem dimBox_growth (r : ℕ) :
    ∃ k, 6 * dimBox g (k+r) ≤ 7 * dimBox g k :=
  short_step (dimBox g) (Fintype.card ι) r (dimBox_pos g 0) (dimBox_le g)

end

end SyracuseQuotient

/-!
# Affine types along a run of disjoint blocks
-/

set_option autoImplicit false

namespace SyracuseVocab

open Filter SyracuseRotation SyracuseQuotient

/-- A finite run with distinct states and a bounded number of affine maps. -/
structure Run (d h N g : ℕ) where
  /-- The state at each cut. -/
  x : ℕ → ℕ
  /-- The type used at each step. -/
  w : ℕ → Fin d
  /-- Dyadic clock for each type. -/
  u : Fin d → ℕ
  /-- Additive term for each type. -/
  M : Fin d → ℕ
  /-- All additive terms are positive. -/
  pos : ∀ a, 0 < M a
  /-- The state is a positive integer. -/
  hx : ∀ i, i ≤ N → 0 < x i
  /-- Heights grow at most one bit per letter. -/
  bound : ∀ i, i ≤ N → x i ≤ 2 ^ ((h+i)*g)
  /-- The sampled cuts are distinct. -/
  distinct : ∀ i j, i ≤ N → j ≤ N → i ≠ j → x i ≠ x j
  /-- Block recurrence. -/
  step : ∀ i, i < N → 2 ^ u (w i) * x (i+1) = 3 ^ g * x i + M (w i)

/-- An infinite run of germs with fixed type labels and uniform height bounds. -/
structure Stream (d : ℕ) where
  /-- Block lengths. -/
  g : ℕ → ℕ
  /-- The length goes to infinity. -/
  hg : ∀ n, n+1 ≤ g n
  /-- Common height coefficient for the maps. -/
  C : ℕ
  /-- Starting height coefficient. -/
  h : ℕ
  /-- The state sequences. -/
  x : ℕ → ℕ → ℕ
  /-- One label per position along the filter. -/
  w : ℕ → Fin d
  /-- Clock sequences. -/
  u : Fin d → ℕ → ℕ
  /-- Offset sequences. -/
  M : Fin d → ℕ → ℕ
  /-- Positive offsets. -/
  pos : ∀ a n, 0 < M a n
  /-- Positive states. -/
  hx : ∀ i n, 0 < x i n
  /-- State height bound. -/
  bound : ∀ i n, x i n ≤ 2 ^ ((h+i)*g n)
  /-- Clock bound. -/
  hu : ∀ a n, u a n ≤ C * g n
  /-- Offset bound. -/
  hM : ∀ a n, M a n ≤ 2 ^ (C * g n)
  /-- Distinct germs. -/
  inj : Function.Injective (fun i => natSeq (x i))
  /-- Every fixed step satisfies the required relation along the filter. -/
  step : ∀ i, ∀ᶠ n in along,
    2 ^ u (w i) n * x (i+1) n = 3 ^ g n * x i n + M (w i) n

end SyracuseVocab

/-!
# Independent tails for affine recurrences

A repeated string of coefficients produces arbitrarily many independent
orbit differences. Once the increments of the finite-dimensional
filtration stabilize, each successive state rises to a new level.
-/

set_option autoImplicit false

namespace SyracuseVocab

open Module
open scoped BigOperators

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]

/-- The space spanned by the initial subspace and its first iterated images. -/
private def orbitSpaces (T : M →ₗ[K] M) (S : Submodule K M) : ℕ → Submodule K M
  | 0 => S
  | n+1 => orbitSpaces T S n ⊔ (orbitSpaces T S n).map T

/-- The orbit spaces form an increasing sequence. -/
private theorem orbitSpaces_mono (T : M →ₗ[K] M) (S : Submodule K M) :
    Monotone (orbitSpaces T S) :=
  monotone_nat_of_le_succ (fun _ => le_sup_left)

/-- Each orbit space generated from a finite-dimensional space is finite-dimensional. -/
private theorem orbitSpaces_finite (T : M →ₗ[K] M) (S : Submodule K M)
    [Module.Finite K S] (n : ℕ) : Module.Finite K (orbitSpaces T S n) := by
  induction n with
  | zero => exact inferInstanceAs (Module.Finite K S)
  | succ n ih =>
    let _ : Module.Finite K (orbitSpaces T S n) := ih
    change Module.Finite K (orbitSpaces T S n ⊔ (orbitSpaces T S n).map T : Submodule K M)
    infer_instance

/-- The linear map takes each level into the next. -/
private theorem orbitSpaces_image (T : M →ₗ[K] M) (S : Submodule K M) (n : ℕ) :
    (orbitSpaces T S n).map T ≤ orbitSpaces T S (n+1) := le_sup_right

/-- Apply one recurrence step at two positions with the same coefficient label. -/
private theorem step_difference {ι : Type} (T : M →ₗ[K] M) (a : ι → K) (b : ι → M)
    (w : ℕ → ι) (x : ℕ → M)
    (hstep : ∀ i, a (w i) • x (i+1) = T (x i) + b (w i))
    {i j : ℕ} (hw : w i = w j) :
    T (x i-x j) = a (w i) • (x (i+1)-x (j+1)) := by
  calc
    _ = (T (x i) + b (w i)) - (T (x j) + b (w i)) := by rw [map_sub]; abel
    _ = _ := by rw [hw, ← hstep j, ← hw, ← hstep i, smul_sub]

/-- Finite words that repeat produce orbit segments too large for a finite-dimensional space. -/
private theorem orbit_escapes {ι : Type} [Finite ι] (T : M →ₗ[K] M)
    (free : ∀ v : M, v ≠ 0 → LinearIndependent K (fun i : ℕ => (T^i) v))
    (a : ι → K) (b : ι → M) (w : ℕ → ι) (x : ℕ → M) (hx : Function.Injective x)
    (hstep : ∀ i, a (w i) • x (i+1) = T (x i) + b (w i))
    (V : Submodule K M) [Module.Finite K V] : ∃ j, x j ∉ V := by
  classical
  by_contra! hmem
  let n := finrank K V + 1
  obtain ⟨i, j, hij, hw⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun a : ℕ => fun z : Fin n => w (a+z.val))
  let v := x i - x j
  have hv : v ≠ 0 := sub_ne_zero.mpr (fun h => hij (hx h))
  have hr (s : ℕ) (hs : s ≤ n) :
      ∃ c : K, (T^s) v = c • (x (i+s) - x (j+s)) := by
    induction s with
    | zero => exact ⟨1, by simp only [pow_zero, Module.End.one_apply, Nat.add_zero, one_smul, v]⟩
    | succ s ih =>
      obtain ⟨c, hc⟩ := ih (Nat.le_of_succ_le hs)
      have hws : w (i+s) = w (j+s) := congrFun hw (⟨s, hs⟩ : Fin n)
      refine ⟨c * a (w (i+s)), ?_⟩
      rw [pow_succ', Module.End.mul_apply, hc, map_smul, step_difference T a b w x hstep hws,
        mul_smul]
      simp only [Nat.add_assoc]
  let z (s : Fin n) : V := ⟨(T^s.val) v, by
    obtain ⟨c, hc⟩ := hr s s.isLt.le
    rw [hc]
    exact V.smul_mem c (V.sub_mem (hmem _) (hmem _))⟩
  have hli : LinearIndependent K z :=
    LinearIndependent.of_comp V.subtype ((free v hv).comp Fin.val Fin.val_injective)
  have hcard : n ≤ finrank K V := by
    simpa only [Fintype.card_fin] using hli.fintype_card_le_finrank
  omega

/-- Growth of the next image is bounded by the current increment, with an injectivity
consequence when the two increments agree. -/
private theorem orbit_increment (T : M →ₗ[K] M) (hT : Function.Injective T)
    (A B : Submodule K M) [Module.Finite K B] (hAB : A ≤ B) (hTB : A.map T ≤ B) :
    finrank K (B ⊔ B.map T : Submodule K M) - finrank K B ≤ finrank K B - finrank K A ∧
      (finrank K (B ⊔ B.map T : Submodule K M) - finrank K B = finrank K B - finrank K A →
        ∀ z ∈ B, T z ∈ B → z ∈ A) := by
  have ha := (Submodule.equivMapOfInjective T hT A).finrank_eq
  have hb := (Submodule.equivMapOfInjective T hT B).finrank_eq
  have hsub := Submodule.finrank_sup_add_finrank_inf_eq B (B.map T)
  have hab := Submodule.finrank_mono hAB
  have hle : A.map T ≤ B ⊓ B.map T := le_inf hTB (Submodule.map_mono hAB)
  have hdim := Submodule.finrank_mono hle
  have hsup := Submodule.finrank_mono (show B ≤ B ⊔ B.map T from le_sup_left)
  constructor
  · omega
  · intro he z hz htz
    have hEq : A.map T = B ⊓ B.map T :=
      Submodule.eq_of_le_of_finrank_eq hle (by omega)
    have hm : T z ∈ B ⊓ B.map T :=
      Submodule.mem_inf.mpr ⟨htz, Submodule.mem_map.mpr ⟨z, hz, rfl⟩⟩
    rw [← hEq] at hm
    obtain ⟨v, hv, heq⟩ := Submodule.mem_map.mp hm
    simpa only [hT heq] using hv

/-- Beyond one level, staying at the same level after applying the map is impossible
for a vector strictly above the preceding level. -/
private theorem orbit_spaces_stable (T : M →ₗ[K] M) (hT : Function.Injective T)
    (S : Submodule K M) [Module.Finite K S] :
    ∃ N : ℕ, ∀ n ≥ N, ∀ v ∈ orbitSpaces T S (n+1),
      T v ∈ orbitSpaces T S (n+1) → v ∈ orbitSpaces T S n := by
  classical
  let V := orbitSpaces T S
  let d (n : ℕ) := finrank K (V (n+1)) - finrank K (V n)
  have hinc (n : ℕ) :
      d (n+1) ≤ d n ∧ (d (n+1) = d n → ∀ z ∈ V (n+1), T z ∈ V (n+1) → z ∈ V n) := by
    let _ : Module.Finite K (V (n+1)) := orbitSpaces_finite T S (n+1)
    exact orbit_increment T hT (V n) (V (n+1)) (orbitSpaces_mono T S (Nat.le_succ n))
      (orbitSpaces_image T S n)
  have hanti : Antitone d := antitone_nat_of_succ_le (fun n => (hinc n).1)
  have hp : ∃ c, ∃ n, d n = c := ⟨d 0, 0, rfl⟩
  obtain ⟨N, hN⟩ := Nat.find_spec hp
  have hstable (n : ℕ) (hn : N ≤ n) : d n = Nat.find hp :=
    le_antisymm ((hanti hn).trans hN.le) (Nat.find_min' hp ⟨n, rfl⟩)
  refine ⟨N, fun n hn => (hinc n).2 ?_⟩
  exact (hstable (n+1) (hn.trans (Nat.le_succ n))).trans (hstable n hn).symm

/-- Vectors lying strictly outside successively larger subspaces are independent. -/
private theorem independent_of_levels (V : ℕ → Submodule K M) (hmono : Monotone V)
    (z : ℕ → M) (hz : ∀ i, z i ∈ V (i+1) ∧ z i ∉ V i) : LinearIndependent K z := by
  classical
  rw [linearIndependent_iff']
  intro s c hsum i hi
  by_contra hne
  let u := s.filter fun j => c j ≠ 0
  have hu : u.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hne⟩⟩
  let j := u.max' hu
  have hj := Finset.mem_filter.mp (Finset.max'_mem u hu)
  have ht : ∑ k ∈ s.erase j, c k • z k ∈ V j := by
    refine (V j).sum_mem fun k hk => ?_
    by_cases hc : c k = 0
    · rw [hc, zero_smul]
      exact (V j).zero_mem
    · have hku : k ∈ u := Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hk, hc⟩
      have hkj : k < j := lt_of_le_of_ne (Finset.le_max' u k hku) (Finset.ne_of_mem_erase hk)
      exact (V j).smul_mem _ (hmono hkj (hz k).1)
  have he : (∑ k ∈ s.erase j, c k • z k) + c j • z j = 0 :=
    (s.sum_erase_add (fun k => c k • z k) hj.1).trans hsum
  have hterm : c j • z j ∈ V j := by
    rw [eq_neg_of_add_eq_zero_right he]
    exact (V j).neg_mem ht
  exact (hz j).2 ((V j).smul_mem_iff hj.2 |>.mp hterm)

/-- An orbit that escapes the stabilized part of the filtration rises at every step. -/
private theorem independent_after_escape (V : ℕ → Submodule K M) (hmono : Monotone V)
    (x : ℕ → M) (N j : ℕ) (hj : x j ∉ V N) (hxj : x j ∈ V j)
    (hup : ∀ i n, x i ∈ V n → x (i+1) ∈ V (n+1))
    (hdesc : ∀ i n, N ≤ n → x i ∈ V (n+1) → x (i+1) ∈ V (n+1) → x i ∈ V n) :
    LinearIndependent K (fun k : ℕ => x (j+k)) := by
  classical
  have hs : ∃ l, x j ∈ V (N+l+1) := ⟨j, hmono (by omega) hxj⟩
  let l := Nat.find hs
  have hstart : x j ∈ V (N+l+1) := Nat.find_spec hs
  have hstart' : x j ∉ V (N+l) := by
    intro hm
    by_cases hzero : l = 0
    · exact hj (by simpa only [hzero, Nat.add_zero] using hm)
    · have hm' : x j ∈ V (N+(l-1)+1) := by
        rwa [show N+(l-1)+1 = N+l by omega]
      exact Nat.find_min hs (show l-1 < l by omega) hm'
  have hlevels (k : ℕ) : x (j+k) ∈ V (N+l+k+1) ∧ x (j+k) ∉ V (N+l+k) := by
    induction k with
    | zero => simpa only [Nat.add_zero] using And.intro hstart hstart'
    | succ k ih =>
      exact ⟨hup (j+k) (N+l+k+1) ih.1, fun hnext =>
        ih.2 (hdesc (j+k) (N+l+k) (by omega) ih.1 hnext)⟩
  exact independent_of_levels (fun k => V (N+l+k)) (fun _ _ hk =>
    hmono (Nat.add_le_add_left hk _)) (fun k => x (j+k)) hlevels

/-- A recurrence with finitely many coefficient pairs and independent nonzero orbits
has a linearly independent tail whenever its states are pairwise distinct. -/
theorem independent_tail {K M ι : Type} [Field K] [AddCommGroup M] [Module K M] [Finite ι]
    (T : M →ₗ[K] M)
    (free : ∀ v : M, v ≠ 0 → LinearIndependent K (fun i : ℕ => (T ^ i) v))
    (a : ι → K) (b : ι → M) (w : ℕ → ι) (x : ℕ → M)
    (ha : ∀ i, a i ≠ 0) (hx : Function.Injective x)
    (hstep : ∀ i, a (w i) • x (i+1) = T (x i) + b (w i)) :
    ∃ j : ℕ, LinearIndependent K (fun k : ℕ => x (j+k)) := by
  have hT : Function.Injective T := by
    intro y z he
    apply sub_eq_zero.mp
    by_contra hne
    exact (free (y-z) hne).ne_zero 1 (by rw [pow_one, map_sub, he, sub_self])
  let S := Submodule.span K (Set.range b ∪ {x 0})
  let _ : Module.Finite K S :=
    Module.Finite.span_of_finite K ((Set.finite_range b).union (Set.finite_singleton _))
  let V := orbitSpaces T S
  have hmono : Monotone V := orbitSpaces_mono T S
  have hb (i n : ℕ) : b (w i) ∈ V n :=
    hmono (Nat.zero_le n) (Submodule.subset_span (Or.inl ⟨w i, rfl⟩))
  have hstep_mem (j n : ℕ) (hj : x j ∈ V n) : x (j+1) ∈ V (n+1) := by
    apply ((V (n+1)).smul_mem_iff (ha (w j))).mp
    rw [hstep]
    exact (V (n+1)).add_mem (orbitSpaces_image T S n (Submodule.mem_map.mpr ⟨_, hj, rfl⟩))
      (hb j (n+1))
  have hxmem (j : ℕ) : x j ∈ V j := by
    induction j with
    | zero => exact Submodule.subset_span (Or.inr rfl)
    | succ j ih => exact hstep_mem j j ih
  obtain ⟨N, hN⟩ := orbit_spaces_stable T hT S
  let _ : Module.Finite K (V N) := orbitSpaces_finite T S N
  obtain ⟨j, hj⟩ := orbit_escapes T free a b w x hx hstep (V N)
  refine ⟨j, independent_after_escape V hmono x N j hj (hxmem j) hstep_mem ?_⟩
  intro i n hn hi hnext
  apply hN n hn _ hi
  have hf := (V (n+1)).smul_mem (a (w i)) hnext
  rw [hstep] at hf
  simpa only [add_sub_cancel_right] using (V (n+1)).sub_mem hf (hb i (n+1))

end SyracuseVocab

/-!
# Rational fields generated by dyadic clocks
-/

set_option autoImplicit false

namespace SyracuseVocab

open Filter SyracuseRotation SyracuseQuotient

noncomputable section

/-- The subfield generated by the given dyadic clocks. -/
def clockField {ι : Type} (u : ι → ℕ → ℕ) : Subfield Scalar :=
  Subfield.closure (Set.range fun i => natSeq (fun n => 2 ^ u i n))

/-- Passage of an integer sequence to its rational germ as a ring homomorphism. -/
def intSample : (ℕ → ℤ) →+* Scalar :=
  sample.comp (RingHom.pi fun n => (Int.castRingHom ℚ).comp (Pi.evalRingHom (fun _ : ℕ => ℤ) n))

/-- The integer sequence homomorphism agrees with the integer germ. -/
theorem intSample_eq (x : ℕ → ℤ) : intSample x = intSeq x := rfl

/-- Evaluation of an integral polynomial in the dyadic clock germs. -/
def clockEval {ι : Type} (u : ι → ℕ → ℕ) : MvPolynomial ι ℤ →+* Scalar :=
  MvPolynomial.eval₂Hom (Int.castRingHom Scalar) (fun i => natSeq (fun n => 2 ^ u i n))

/-- Evaluation at each coordinate before passage to the comparison filter. -/
def clockSeq {ι : Type} (u : ι → ℕ → ℕ) (p : MvPolynomial ι ℤ) (n : ℕ) : ℤ :=
  MvPolynomial.eval₂Hom (RingHom.id ℤ) (fun i => (2 : ℤ) ^ u i n) p

/-- Pointwise and germ evaluation of integral polynomials agree. -/
theorem clockEval_eq {ι : Type} (u : ι → ℕ → ℕ) (p : MvPolynomial ι ℤ) :
    clockEval u p = intSample (clockSeq u p) := by
  let φ : MvPolynomial ι ℤ →+* (ℕ → ℤ) := RingHom.pi
    (fun n => MvPolynomial.eval₂Hom (RingHom.id ℤ) (fun i => (2 : ℤ) ^ u i n))
  change clockEval u p = (intSample.comp φ) p
  suffices clockEval u = intSample.comp φ by rw [this]
  ext i
  · change clockEval u (MvPolynomial.C i) = intSample (φ (MvPolynomial.C i))
    have he : φ (MvPolynomial.C i) = (i : ℕ → ℤ) := by
      ext n
      simp [φ]
    rw [he]
    simp [clockEval]
  · change clockEval u (MvPolynomial.X i) = intSample (φ (MvPolynomial.X i))
    have he : φ (MvPolynomial.X i) = fun n => (2 : ℤ)^u i n := by
      ext n
      simp [φ]
    rw [he, intSample_eq]
    simp only [clockEval, MvPolynomial.eval₂Hom_X']
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun n => by push_cast; rfl

/-- Products of powers of clocks have the sum of their pointwise exponents. -/
private theorem clock_prod {ι : Type} [Fintype ι] (u : ι → ℕ → ℕ) (e : ι → ℕ) :
    (∏ i, natSeq (fun n => 2 ^ u i n) ^ e i) =
      natSeq (fun n => 2 ^ (∑ i, e i * u i n)) := by
  unfold natSeq
  simp_rw [← map_pow]
  rw [← map_prod]
  congr 1
  ext n
  push_cast
  simp only [Finset.prod_apply, Pi.pow_apply, ← pow_mul, ← Finset.prod_pow_eq_pow_sum, Nat.mul_comm]

/-- Every dyadic monomial belongs to the field of its generators. -/
theorem mono_mem_clockField {ι : Type} [Fintype ι] (u : ι → ℕ → ℕ) {q : ℕ} (e : Powers ι q) :
    mono u e ∈ clockField u := by
  rw [show mono u e = ∏ i, natSeq (fun n => 2 ^ u i n) ^ (e i : ℕ) from
    (clock_prod u fun i => (e i : ℕ)).symm]
  exact (clockField u).prod_mem fun i _ => (clockField u).pow_mem
    (Subfield.subset_closure ⟨i, rfl⟩) _

/-- An integral polynomial evaluation is contained in a finite monomial box. -/
theorem clockEval_mem_box {ι : Type} [Fintype ι] (u : ι → ℕ → ℕ) (p : MvPolynomial ι ℤ) :
    ∃ q : ℕ, clockEval u p ∈ box u q := by
  classical
  let q := p.support.sup fun e => (Finset.univ : Finset ι).sup (fun i => e i)
  refine ⟨q, ?_⟩
  nth_rw 1 [p.as_sum]
  rw [map_sum]
  apply (box u q).sum_mem
  intro e he
  let e' : Powers ι q := fun i => ⟨e i, Nat.lt_succ_of_le
    ((Finset.le_sup (s := Finset.univ) (f := fun i : ι => e i) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun a : ι →₀ ℕ => (Finset.univ : Finset ι).sup (fun j => a j)) he))⟩
  rw [show clockEval u (MvPolynomial.monomial e (p.coeff e)) = _ from
    MvPolynomial.eval₂Hom_monomial _ _ _ _]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), clock_prod u (fun i => e i)]
  have hm : mono u e' ∈ box u q := Submodule.subset_span (Set.mem_range_self e')
  change ((p.coeff e : ℤ) : Scalar) * mono u e' ∈ (box u q).toAddSubgroup
  simpa only [zsmul_eq_mul] using (box u q).toAddSubgroup.zsmul_mem hm (p.coeff e)

/-- Elements of the clock field are fractions of integral polynomial evaluations. -/
theorem clock_fraction {ι : Type} (u : ι → ℕ → ℕ) (x : Scalar) (hx : x ∈ clockField u) :
    ∃ p q : MvPolynomial ι ℤ, clockEval u q ≠ 0 ∧ clockEval u p = clockEval u q * x := by
  classical
  apply Subfield.closure_induction (p := fun y _ =>
    ∃ p q : MvPolynomial ι ℤ, clockEval u q ≠ 0 ∧ clockEval u p = clockEval u q * y)
    ?_ ?_ ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i, rfl⟩
    exact ⟨MvPolynomial.X i, 1, by simp, by simp [clockEval]⟩
  · exact ⟨1, 1, by simp, by simp⟩
  · rintro a b _ _ ⟨p, q, hq, hp⟩ ⟨r, s, hs, hr⟩
    refine ⟨p*s+q*r, q*s, by simpa only [map_mul] using mul_ne_zero hq hs, ?_⟩
    simp only [map_add, map_mul, hp, hr]
    ring
  · rintro a _ ⟨p, q, hq, hp⟩
    exact ⟨-p, q, hq, by simp [hp]⟩
  · rintro a _ ⟨p, q, hq, hp⟩
    by_cases ha : a = 0
    · exact ⟨0, 1, by simp, by simp [ha]⟩
    exact ⟨q, p, hp ▸ mul_ne_zero hq ha, by rw [hp, mul_assoc, mul_inv_cancel₀ ha, mul_one]⟩
  · rintro a b _ _ ⟨p, q, hq, hp⟩ ⟨r, s, hs, hr⟩
    refine ⟨p*r, q*s, by simpa only [map_mul] using mul_ne_zero hq hs, ?_⟩
    simp only [map_mul, hp, hr]
    ring

end

end SyracuseVocab

/-!
# The input to the three-place argument

The first proposition states the general p-adic subspace theorem in
the same form as Prove2Me. The second is its required arithmetic
consequence for positive integer triples.
-/

set_option autoImplicit false

namespace SyracuseSparse

/-- Integer-vector formulation with real and p-adic algebraic forms. -/
def subspace : Prop :=
  ∀ (n : ℕ) (_hn : 2 ≤ n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin n) (Fin n) ℝ)
    (_hL_inf_alg : ∀ i j, IsAlgebraic ℚ (L_inf i j))
    (_hL_inf_det : L_inf.det ≠ 0)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin n) (Fin n) ℚ_[p])
    (_hL_p_alg : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → ∀ i j, IsAlgebraic ℚ (L_p p i j))
    (_hL_p_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det ≠ 0)
    (δ : ℝ) (_hδ : 0 < δ),
    ∃ (T : Finset (Submodule ℚ (Fin n → ℚ))),
      (∀ V ∈ T, V ≠ ⊤) ∧
      ∀ x : Fin n → ℤ, x ≠ 0 →
        (∏ i : Fin n, |L_inf.mulVec (fun j => (x j : ℝ)) i|) *
          (∏ p : {p : ℕ // p ∈ S},
            haveI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
            ∏ i : Fin n, ‖(L_p p.1).mulVec (fun j => (x j : ℚ_[p.1])) i‖) <
          ((Finset.univ.sup (fun i => (x i).natAbs) : ℕ) : ℝ) ^ (-δ) →
        ∃ V ∈ T, (fun j => (x j : ℚ)) ∈ V

/-- The product constraint on separated triples at the primes two and three. -/
def triple_estimate : Prop :=
  ∀ m : ℕ, 0 < m → ∃ Q : ℕ, 1 ≤ Q ∧ ∀ X Y U a b k : ℕ,
    0 < X → Q*X < Y → Q*Y < U → U = 2^k * X →
    2^a ∣ Y-X → 3^b ∣ U-Y → (2^a * 3^b)^m ≤ (X^2 * Y)^m * U

end SyracuseSparse

/-!
# Finite consequences of the rational subspace theorem

Both propositions are targets. The first records the common
two-prime calculation for arbitrary finite sets of coordinates.
The second concerns two outputs at one marked row.
-/

set_option autoImplicit false

namespace SyracuseAmp

/-- A strict integral product deficit puts the vector on one of finitely many hyperplanes. -/
def integer_cover : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι], 2 ≤ Fintype.card ι →
    ∀ L M : Matrix ι ι ℤ, L.det ≠ 0 → M.det ≠ 0 →
    ∀ r : ℕ, 0 < r →
    ∃ T : Finset (ι → ℤ), (∀ c ∈ T, c ≠ 0) ∧
      ∀ (x a b : ι → ℕ) (U : ℕ),
        (∀ i, 0 < x i) → (∀ i, x i ≤ U) →
        (∀ i, (2 : ℤ)^(a i) ∣ L.mulVec (fun j => (x j : ℤ)) i) →
        (∀ i, (3 : ℤ)^(b i) ∣ M.mulVec (fun j => (x j : ℤ)) i) →
        (∏ i, x i)^r * U < (∏ i, 2^(a i) * 3^(b i))^r →
          ∃ c ∈ T, (∑ i, c i * (x i : ℤ)) = 0

/-- The mixed divisibility estimate with a uniform threshold for each loss exponent. -/
def pair_estimate : Prop :=
  ∀ r : ℕ, 0 < r → ∃ H₀ : ℕ, ∀ X Y a b k H : ℕ,
    H₀ ≤ H → 0 < X → 0 < Y → X ≠ Y → 2^k * X ≠ Y →
    2^k * X ≤ H → Y ≤ H →
    (2 : ℤ)^a ∣ (X : ℤ) - Y →
    (3 : ℤ)^b ∣ (2 : ℤ)^k * X - Y →
    (2^a * 3^b)^r ≤ (X * Y)^r * H

end SyracuseAmp

/-!
# Comparison of two integral bases

Fixed rational changes of basis give fixed integer forms after
clearing denominators. Independence of sequence germs then excludes
the finitely many relations from the integer cover.
-/

set_option autoImplicit false

namespace SyracuseQuotient

open Filter SyracuseRotation
open scoped BigOperators

/-- Taking the germ commutes with fixed rational linear combinations. -/
private theorem germ_sum {ι : Type} [Fintype ι] (c : ι → ℚ) (f : ι → ℕ → ℚ) :
    ((fun n => ∑ i, c i * f i n) : Germ along ℚ) =
      ∑ i, c i • (f i : Germ along ℚ) := by
  let φ := Germ.coeRingHom (R := ℚ) along
  change φ _ = _
  have h : (fun n => ∑ i, c i * f i n) = ∑ i, c i • f i := by
    ext n
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [h, map_sum]
  exact Finset.sum_congr rfl (fun i _ => Germ.coe_smul (c i) (f i))

/-- A nonzero fixed integer equation fails eventually on independent germs. -/
private theorem eventually_no_relation {ι : Type} [Fintype ι] (x : ι → ℕ → ℕ)
    (hX : LinearIndependent ℚ (fun i => (↑(fun n => (x i n : ℚ)) : Germ along ℚ)))
    (c : ι → ℤ) (hc : c ≠ 0) :
    ∀ᶠ n in along, (∑ i, c i * (x i n : ℤ)) ≠ 0 := by
  apply Ultrafilter.eventually_not.mpr
  intro he
  have hzero : ((fun n => ∑ i, (c i : ℚ) * (x i n : ℚ)) : Germ along ℚ) = 0 := by
    apply Germ.coe_eq.mpr
    filter_upwards [he] with n hn
    exact_mod_cast hn
  rw [germ_sum] at hzero
  apply hc
  funext i
  have hi := (linearIndependent_iff'.mp hX) Finset.univ (fun j => (c j : ℚ)) hzero i
    (Finset.mem_univ i)
  exact_mod_cast hi

/-- A single positive denominator clears all entries of a rational matrix. -/
private theorem integer_matrix {ι : Type} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℚ) (hR : R.det ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ ∃ M : Matrix ι ι ℤ, M.det ≠ 0 ∧
      ∀ i j, (M i j : ℚ) = (k : ℚ) * R i j := by
  let k := ∏ e : ι × ι, (R e.1 e.2).den
  have hk : 0 < k := Finset.prod_pos (fun e _ => (R e.1 e.2).den_pos)
  let M : Matrix ι ι ℤ := fun i j => (k / (R i j).den : ℕ) * (R i j).num
  have hM (i j : ι) : (M i j : ℚ) = (k : ℚ) * R i j := by
    have hd : (R i j).den ∣ k :=
      Finset.dvd_prod_of_mem (fun e : ι × ι => (R e.1 e.2).den) (Finset.mem_univ (i, j))
    have hmul : ((k / (R i j).den : ℕ) : ℚ) * ((R i j).den : ℚ) = (k : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hd
    have hf : ((R i j).den : ℚ) * R i j = ((R i j).num : ℚ) := by
      calc
        _ = ((R i j).den : ℚ) * ((R i j).num / (R i j).den) := by rw [Rat.num_div_den]
        _ = _ := by
          field_simp [(show ((R i j).den : ℚ) ≠ 0 by exact_mod_cast (R i j).den_ne_zero)]
    calc
      (M i j : ℚ) = ((k / (R i j).den : ℕ) : ℚ) * ((R i j).num : ℚ) := by
        simp only [M, Int.cast_mul, Int.cast_natCast]
      _ = (k : ℚ) * R i j := by rw [← hf, ← mul_assoc, hmul]
  have hmap : (Int.castRingHom ℚ).mapMatrix M = (k : ℚ) • R := by
    ext i j
    exact hM i j
  refine ⟨k, hk, M, ?_, hM⟩
  intro he
  have he' : (Int.castRingHom ℚ) M.det = 0 := by rw [he, map_zero]
  rw [RingHom.map_det, hmap, Matrix.det_smul] at he'
  exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hk.ne')) hR he'

/-- Reexpress the second independent family by nonsingular integer forms in the first. -/
private theorem germ_forms {ι : Type} [Fintype ι] [DecidableEq ι]
    (x : ι → ℕ → ℕ) (z : ι → ℕ → ℤ)
    (hZ : LinearIndependent ℚ (fun i => (↑(fun n => (z i n : ℚ)) : Germ along ℚ)))
    (hspan : ∀ i, (↑(fun n => (z i n : ℚ)) : Germ along ℚ) ∈
      Submodule.span ℚ (Set.range (fun i => (↑(fun n => (x i n : ℚ)) : Germ along ℚ)))) :
    ∃ k : ℕ, 0 < k ∧ ∃ M : Matrix ι ι ℤ, M.det ≠ 0 ∧
      ∀ᶠ n in along, ∀ i, M.mulVec (fun j => (x j n : ℤ)) i = (k : ℤ) * z i n := by
  let X (i : ι) : Germ along ℚ := ↑(fun n => (x i n : ℚ))
  let Z (i : ι) : Germ along ℚ := ↑(fun n => (z i n : ℚ))
  have hrep (i : ι) : ∃ c : ι → ℚ, ∑ j, c j • X j = Z i :=
    (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hspan i)
  choose R hR using hrep
  let C : Matrix ι ι ℚ := R
  let f := Fintype.linearCombination ℚ X
  have hf (i : ι) : f (C.row i) = Z i := hR i
  have hrows : LinearIndependent ℚ C.row := by
    refine linearIndependent_iff'.mpr fun s c he i hi => ?_
    apply (linearIndependent_iff'.mp hZ) s c _ i hi
    have H := congrArg f he
    simpa only [map_sum, map_smul, map_zero, hf] using H
  have hdet : C.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det C).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hrows)).ne_zero
  obtain ⟨k, hk, M, hM, hentry⟩ := integer_matrix C hdet
  refine ⟨k, hk, M, hM, ?_⟩
  have he (i : ι) :
      ((fun n => ∑ j, (M i j : ℚ) * (x j n : ℚ)) : Germ along ℚ) =
        ((fun n => (k : ℚ) * (z i n : ℚ)) : Germ along ℚ) := by
    calc
      _ = ∑ j, (M i j : ℚ) • X j := germ_sum _ _
      _ = (k : ℚ) • Z i := by
        calc
          _ = ∑ j, (k : ℚ) • (R i j • X j) := by simp only [hentry, C, mul_smul]
          _ = (k : ℚ) • (∑ j, R i j • X j) := by
            have hscale (v : Germ along ℚ) :
                (k : ℚ) • v = ((fun _ : ℕ => (k : ℚ)) : Germ along ℚ) * v :=
              Germ.inductionOn v (fun f => by
                change ((fun n => (k : ℚ) • f n) : Germ along ℚ) =
                  ((fun n => (k : ℚ) * f n) : Germ along ℚ)
                simp only [smul_eq_mul])
            simp only [hscale, Finset.mul_sum]
          _ = _ := by rw [hR]
      _ = _ := (Germ.coe_smul (k : ℚ) (fun n => (z i n : ℚ))).symm
  filter_upwards [Filter.eventually_all.mpr (fun i => Germ.coe_eq.mp (he i))] with n hn i
  have hni := hn i
  unfold Matrix.mulVec dotProduct
  exact_mod_cast hni

/-- Coprimality combines the two prime powers in dimension one. -/
private theorem single_comparison (x a b m : ℕ) (s : ℤ)
    (hx : 0 < x) (hs : s ≠ 0)
    (ha : 2^a ∣ x) (hb : (3 : ℤ)^b ∣ s * (x : ℤ)) :
    (2^a * 3^b)^m ≤ x^m * s.natAbs^m := by
  have h₂ : 2^a ∣ s.natAbs * x := dvd_mul_of_dvd_right ha _
  obtain ⟨w, hw⟩ := hb
  have h₃ : 3^b ∣ s.natAbs * x := by
    refine ⟨w.natAbs, ?_⟩
    have h3 : (3 : ℤ).natAbs = 3 := rfl
    simpa only [Int.natAbs_mul, Int.natAbs_pow, h3, Int.natAbs_natCast]
      using congrArg Int.natAbs hw
  have hp : Nat.Coprime (2^a) (3^b) := (by decide : Nat.Coprime 2 3).pow _ _
  have hd : 2^a * 3^b ∣ s.natAbs * x := hp.mul_dvd_of_dvd_of_dvd h₂ h₃
  have hl := Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.mul_pos (Int.natAbs_pos.mpr hs) hx) hd) m
  simpa only [mul_pow, mul_comm (s.natAbs^m)] using hl

/-- Independent integral bases give a uniform finite-power comparison of their divisibilities. -/
theorem compare_bases (hc : SyracuseAmp.integer_cover) {ι κ : Type}
    [Fintype ι] [Fintype κ] (x : ι → ℕ → ℕ) (z : κ → ℕ → ℤ)
    (a : ι → ℕ → ℕ) (b : κ → ℕ → ℕ)
    (hx : ∀ i n, 0 < x i n) (ha : ∀ i n, 2^a i n ∣ x i n)
    (hb : ∀ i n, (3 : ℤ)^b i n ∣ z i n)
    (hX : LinearIndependent ℚ (fun i => (↑(fun n => (x i n : ℚ)) : Germ along ℚ)))
    (hZ : LinearIndependent ℚ (fun i => (↑(fun n => (z i n : ℚ)) : Germ along ℚ)))
    (hspan : ∀ i, (↑(fun n => (z i n : ℚ)) : Germ along ℚ) ∈
      Submodule.span ℚ (Set.range (fun i => (↑(fun n => (x i n : ℚ)) : Germ along ℚ))))
    (hcard : Fintype.card κ = Fintype.card ι) (m : ℕ) (hm : 0 < m) :
    ∃ q : ℕ, 0 < q ∧ ∀ᶠ n in along, ∀ U : ℕ, 0 < U → (∀ i, x i n ≤ U) →
      ((∏ i, 2^a i n) * (∏ j, 3^b j n))^m ≤ (∏ i, x i n)^m * U * q := by
  classical
  let e : ι ≃ κ := Fintype.equivOfCardEq hcard.symm
  let B (i : ι) (n : ℕ) := b (e i) n
  have hprod (n : ℕ) : (∏ j : κ, 3^b j n) = ∏ i : ι, 3^B i n :=
    (e.prod_comp (fun j : κ => (3 : ℕ)^b j n)).symm
  obtain ⟨k, _, M, hM, he⟩ := germ_forms x (fun i => z (e i))
    (hZ.comp e e.injective) (fun i => hspan (e i))
  have hthree : ∀ᶠ n in along, ∀ i : ι,
      (3 : ℤ)^B i n ∣ M.mulVec (fun j => (x j n : ℤ)) i := by
    filter_upwards [he] with n hn i
    rw [hn i]
    exact dvd_mul_of_dvd_right (hb (e i) n) _
  by_cases hdim : 2 ≤ Fintype.card ι
  · obtain ⟨T, hT, hcover⟩ := hc ι hdim (1 : Matrix ι ι ℤ) M (by simp) hM m hm
    have havoid : ∀ᶠ n in along, ∀ c : ↥T, (∑ i, c.1 i * (x i n : ℤ)) ≠ 0 :=
      Filter.eventually_all.mpr (fun c => eventually_no_relation x hX c (hT c c.2))
    refine ⟨1, Nat.one_pos, ?_⟩
    filter_upwards [hthree, havoid] with n ht hn U _ hU
    rw [hprod, ← Finset.prod_mul_distrib, mul_one]
    apply le_of_not_gt
    intro hbad
    have htwo (i : ι) : (2 : ℤ)^a i n ∣
        (1 : Matrix ι ι ℤ).mulVec (fun j => (x j n : ℤ)) i := by
      rw [Matrix.one_mulVec]
      exact_mod_cast ha i n
    obtain ⟨c, hcT, hcn⟩ := hcover (fun i => x i n) (fun i => a i n) (fun i => B i n)
      U (fun i => hx i n) hU htwo ht hbad
    exact hn ⟨c, hcT⟩ hcn
  · by_cases hzero : Fintype.card ι = 0
    · let _ := Fintype.card_eq_zero_iff.mp hzero
      refine ⟨1, Nat.one_pos, Filter.Eventually.of_forall fun n U hU _ => ?_⟩
      simpa only [hprod, Fintype.prod_empty, one_mul, mul_one, one_pow] using (show 1 ≤ U from hU)
    · obtain ⟨u⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp (by omega : Fintype.card ι = 1)
      let _ : Unique ι := u
      let i : ι := default
      have hi : M i i ≠ 0 := by
        simpa only [Matrix.det_unique, i] using hM
      refine ⟨(M i i).natAbs^m, pow_pos (Int.natAbs_pos.mpr hi) _, ?_⟩
      filter_upwards [hthree] with n hn U hU _
      have hd : (3 : ℤ)^B i n ∣ M i i * (x i n : ℤ) := by
        simpa only [Matrix.mulVec, dotProduct, Fintype.sum_unique, i] using hn i
      rw [hprod]
      simp only [Fintype.prod_unique]
      have h := single_comparison (x i n) (a i n) (B i n) m (M i i) (hx i n) hi (ha i n) hd
      have h' : (x i n)^m ≤ (x i n)^m * U := by
        simpa only [mul_one] using Nat.mul_le_mul_left ((x i n)^m) (show 1 ≤ U from hU)
      exact h.trans (Nat.mul_le_mul_right _ h')

end SyracuseQuotient

/-!
# Ternary divisibility of dyadic combinations
-/

set_option autoImplicit false

namespace SyracuseVocab

open Filter SyracuseRotation SyracuseQuotient Submodule

noncomputable section

/-- An independent subfamily extends to a basis of the span of the family. -/
private theorem basis_extension {ι : Type} (v : ι → Scalar) (s : Set ι)
    (hs : LinearIndepOn ℚ v s) :
    ∃ b : Set ι, s ⊆ b ∧ LinearIndependent ℚ (fun i : b => v i) ∧
      span ℚ (Set.range (fun i : b => v i)) = span ℚ (Set.range v) := by
  obtain ⟨b, _, hsb, hr, hli⟩ := exists_linearIndepOn_extension hs (Set.subset_univ s)
  refine ⟨b, hsb, hli, ?_⟩
  have hset : Set.range (fun i : b => v i) = v '' b := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, i.property, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  rw [hset]
  apply le_antisymm (span_mono (Set.image_subset_range _ _))
  exact span_le.mpr (by simpa only [Set.image_univ] using hr)

/-- An integral germ in a dyadic box vanishes if it has a full ternary clock divisor. -/
theorem dyadic_dvd_zero (hc : SyracuseAmp.integer_cover) {ι : Type} [Fintype ι]
    (g : ℕ → ℕ) (u : ι → ℕ → ℕ) (C q : ℕ) (hg : ∀ n, n+1 ≤ g n)
    (hu : ∀ i n, u i n ≤ C*g n) (Y : ℕ → ℤ)
    (hY : intSeq Y ∈ box u q) (hd : ∀ᶠ n in along, (3 : ℤ)^g n ∣ Y n) :
    intSeq Y = 0 := by
  classical
  by_contra hn
  obtain ⟨b, _, hb, hspan⟩ := basis_extension (fun e : Powers ι q => mono u e) ∅
    (linearIndepOn_empty ℚ (fun e : Powers ι q => mono u e))
  let a (i : b) (n : ℕ) := degree u i.val n
  let x (i : b) (n : ℕ) : ℕ := 2 ^ a i n
  let y (n : ℕ) := if (3 : ℤ)^g n ∣ Y n then Y n else 0
  have hy : intSeq y = intSeq Y := by
    apply Germ.coe_eq.mpr
    filter_upwards [hd] with n h
    simp only [y, if_pos h]
  let z (i : Option b) (n : ℕ) : ℤ := i.elim (y n) (fun j => x j n)
  let vz (i : Option b) := intSeq (z i)
  let B (i : Option b) (n : ℕ) : ℕ := i.elim (g n) (fun _ => 0)
  have hnz : vz none ≠ 0 := by change intSeq y ≠ 0; rw [hy]; exact hn
  obtain ⟨t, hnt, ht, htspan⟩ := basis_extension vz {none}
    ((linearIndepOn_singleton_iff ℚ).mpr hnz)
  have hnone : (none : Option b) ∈ t := hnt (Set.mem_singleton _)
  let _ : Fintype b := Fintype.ofFinite _
  let _ : Fintype t := Fintype.ofFinite _
  have htfull : span ℚ (Set.range (fun i : t => vz i)) =
      span ℚ (Set.range (fun i : b => mono u i.val)) := by
    rw [htspan, hspan]
    apply le_antisymm
    · refine span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      cases i with
      | none => change intSeq y ∈ box u q; rw [hy]; exact hY
      | some j =>
        change mono u j.val ∈ box u q
        exact subset_span (Set.mem_range_self j.val)
    · rw [← hspan]
      refine span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact subset_span ⟨some i, rfl⟩
  have hcard : Fintype.card t = Fintype.card b := by
    rw [← finrank_span_eq_card ht, htfull, finrank_span_eq_card hb]
  have hz (i : Option b) (n : ℕ) : (3 : ℤ)^B i n ∣ z i n := by
    cases i with
    | none =>
      change (3 : ℤ)^g n ∣ y n
      by_cases hh : (3 : ℤ)^g n ∣ Y n <;> simp [y, hh]
    | some i => simp [B, z]
  let D := Fintype.card ι * (q*C)
  have hxle (i : b) (n : ℕ) : x i n ≤ 2 ^ (D*g n) := by
    refine Nat.pow_le_pow_right (by decide) ?_
    have hdeg := degree_le u i.val n (C*g n) (fun j => hu j n)
    simpa only [D, a, Nat.mul_assoc] using hdeg
  have hzspan (i : t) : vz i ∈ span ℚ (Set.range (fun i : b => mono u i.val)) := by
    rw [← htfull]
    exact subset_span (Set.mem_range_self i)
  obtain ⟨Q, _, hcompare⟩ := compare_bases hc x (fun i : t => z i) a (fun i : t => B i)
    (fun _ _ => pow_pos (by decide) _) (fun _ _ => dvd_rfl) (fun i n => hz i n) hb ht
    hzspan hcard (D+1) (by omega)
  have hlarge : ∀ᶠ n in along, Q < 2 ^ g n := along_le (eventually_atTop.mpr
    ⟨Q, fun n hQ => (hQ.trans_lt Nat.lt_two_pow_self).trans_le
      (Nat.pow_le_pow_right (by decide) ((Nat.le_succ n).trans (hg n)))⟩)
  obtain ⟨n, hcmp, hlarge⟩ := (hcompare.and hlarge).exists
  have hh := hcmp (2 ^ (D*g n)) (pow_pos (by decide) _) (fun i => hxle i n)
  let P := ∏ i : b, x i n
  let R := ∏ j : t, (3 : ℕ)^B j n
  have hP : 0 < P := Finset.prod_pos (fun _ _ => pow_pos (by decide) _)
  have hR : 3^g n ≤ R := by
    apply Nat.le_of_dvd (Finset.prod_pos fun _ _ => pow_pos (by decide) _)
    exact Finset.dvd_prod_of_mem (fun i : t => (3 : ℕ)^B i n) (Finset.mem_univ ⟨none, hnone⟩)
  change (P * R)^(D+1) ≤ P^(D+1) * 2^(D*g n) * Q at hh
  rw [mul_pow, mul_assoc] at hh
  have hle := le_of_mul_le_mul_left hh (pow_pos hP (D+1))
  have hv : (2 : ℕ)^(D*g n) * 2^g n ≤ 2^(D*g n) * Q := calc
    _ = (2^g n)^(D+1) := by rw [← pow_add, ← pow_mul]; congr 1; ring
    _ ≤ (3^g n)^(D+1) := Nat.pow_le_pow_left (Nat.pow_le_pow_left (by decide) _) _
    _ ≤ R^(D+1) := Nat.pow_le_pow_left hR _
    _ ≤ _ := hle
  exact hlarge.not_ge (le_of_mul_le_mul_left hv (pow_pos (by decide) _))

end

end SyracuseVocab

/-!
# Independence of ternary powers over the dyadic clock field
-/

set_option autoImplicit false

namespace SyracuseVocab

open Filter SyracuseRotation SyracuseQuotient

noncomputable section

/-- Finitely many clock field coefficients share an integral polynomial denominator. -/
private theorem clock_clear {ι β : Type} (u : ι → ℕ → ℕ) (s : Finset β)
    (c : β → clockField u) :
    ∃ D : Scalar, D ≠ 0 ∧ ∃ p : β → MvPolynomial ι ℤ,
      ∀ i ∈ s, clockEval u (p i) = D * (c i : Scalar) := by
  classical
  choose p q hq hp using fun i => clock_fraction u (c i : Scalar) (c i).property
  let D := ∏ i ∈ s, clockEval u (q i)
  refine ⟨D, Finset.prod_ne_zero_iff.mpr (fun i _ => hq i),
    fun i => p i * ∏ j ∈ s.erase i, q j, ?_⟩
  intro i hi
  simp only [map_mul, map_prod, hp]
  unfold D
  rw [← Finset.mul_prod_erase s (fun j => clockEval u (q j)) hi]
  ring

/-- A ternary clock has the same germ from natural and integer representatives. -/
private theorem intSample_ternary (g : ℕ → ℕ) :
    intSample (fun n => (3 : ℤ)^g n) = natSeq (fun n => 3^g n) := by
  rw [intSample_eq]
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun n => by push_cast; rfl

/-- The powers of a growing ternary clock are independent over the dyadic clock field. -/
theorem ternary_independent (hc : SyracuseAmp.integer_cover) {ι : Type} [Fintype ι]
    (g : ℕ → ℕ) (u : ι → ℕ → ℕ) (C : ℕ) (hg : ∀ n, n+1 ≤ g n)
    (hu : ∀ i n, u i n ≤ C*g n) :
    LinearIndependent (clockField u) (fun i : ℕ => (natSeq (fun n => 3 ^ g n)) ^ i) := by
  classical
  rw [linearIndependent_iff']
  intro s c h i hi
  by_contra hci
  let z := natSeq (fun n => 3^g n)
  have hz : z ≠ 0 := by
    intro hz
    have he : ((fun n => ((3^g n : ℕ) : ℚ)) : Scalar) = ((fun _ : ℕ => (0 : ℚ)) : Scalar) := hz
    obtain ⟨n, hn⟩ := (Germ.coe_eq.mp he).exists
    change ((3^g n : ℕ) : ℚ) = 0 at hn
    exact (pow_ne_zero (g n) (by decide : (3 : ℕ) ≠ 0)) (by exact_mod_cast hn)
  let t := s.filter (fun j => c j ≠ 0)
  have ht : t.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hci⟩⟩
  let l := t.min' ht
  have hl : l ∈ t := t.min'_mem ht
  have hcl : c l ≠ 0 := (Finset.mem_filter.mp hl).2
  have hle (j : ℕ) (hj : j ∈ t) : l ≤ j := t.min'_le j hj
  have hs : ∑ j ∈ t, (c j : Scalar) * z^j = 0 := by
    calc
      _ = ∑ j ∈ s, c j • z^j := by
        rw [show t = s.filter (fun j => c j ≠ 0) from rfl, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : c j = 0 <;> simp [hj, Subfield.smul_def, smul_eq_mul]
      _ = _ := h
  obtain ⟨D, hD, p, hp⟩ := clock_clear u t c
  have hpl : clockEval u (p l) ≠ 0 := by
    rw [hp l hl]
    exact mul_ne_zero hD (fun he => hcl (Subtype.ext he))
  have hsum : ∑ j ∈ t, clockEval u (p j) * z^j = 0 := by
    calc
      _ = D * (∑ j ∈ t, (c j : Scalar) * z^j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j hj => by rw [hp j hj, mul_assoc]
      _ = 0 := by rw [hs, mul_zero]
  have hshift : ∑ j ∈ t, clockEval u (p j) * z^(j-l) = 0 := by
    have he : z^l * (∑ j ∈ t, clockEval u (p j) * z^(j-l)) = 0 := by
      rw [Finset.mul_sum]
      calc
        _ = ∑ j ∈ t, clockEval u (p j) * z^j := by
          apply Finset.sum_congr rfl
          intro j hj
          have hj' : l+(j-l)=j := by have := hle j hj; omega
          rw [mul_left_comm, ← pow_add, hj']
        _ = _ := hsum
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero l hz)
  let P (n : ℕ) := ∑ j ∈ t, clockSeq u (p j) n * ((3 : ℤ)^g n)^(j-l)
  have hP : intSample P = 0 := by
    have he : P = ∑ j ∈ t, clockSeq u (p j) * (fun n => (3 : ℤ)^g n)^(j-l) := by
      ext n
      simp only [P, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply]
    rw [he, map_sum]
    simp only [map_mul, map_pow, ← clockEval_eq, intSample_ternary]
    exact hshift
  have hP₀ : ∀ᶠ n in along, P n = 0 := by
    rw [intSample_eq] at hP
    have he : ((fun n => (P n : ℚ)) : Scalar) = ((fun _ : ℕ => (0 : ℚ)) : Scalar) := hP
    filter_upwards [Germ.coe_eq.mp he] with n hn
    exact_mod_cast hn
  have hd : ∀ᶠ n in along, (3 : ℤ)^g n ∣ clockSeq u (p l) n := by
    filter_upwards [hP₀] with n hn
    let f (j : ℕ) := clockSeq u (p j) n * ((3 : ℤ)^g n)^(j-l)
    have hdiv : (3 : ℤ)^g n ∣ ∑ j ∈ t.erase l, f j := by
      apply Finset.dvd_sum
      intro j hj
      have hh := Finset.mem_erase.mp hj
      have hpos : 1 ≤ j-l := by have := hle j hh.2; omega
      apply dvd_mul_of_dvd_right
      simpa only [pow_one] using pow_dvd_pow ((3 : ℤ)^g n) hpos
    have hsplit : (∑ j ∈ t.erase l, f j) + clockSeq u (p l) n = 0 := by
      have hf : f l = clockSeq u (p l) n := by simp [f]
      rw [← hf, Finset.sum_erase_add _ _ hl]
      exact hn
    have he := eq_neg_of_add_eq_zero_right hsplit
    rw [he]
    exact dvd_neg.mpr hdiv
  obtain ⟨q, hq⟩ := clockEval_mem_box u (p l)
  rw [clockEval_eq, intSample_eq] at hpl hq
  exact hpl (dyadic_dvd_zero hc g u C q hg hu _ hq hd)

end

end SyracuseVocab

/-!
# A tail of independent states over the field of clock powers
-/

set_option autoImplicit false

namespace SyracuseVocab

open Filter SyracuseRotation SyracuseQuotient Module Submodule

noncomputable section

/-- A positive sequence represents a nonzero scalar. -/
theorem positive_scalar {f : ℕ → ℕ} (hf : ∀ n, 0 < f n) : natSeq f ≠ 0 := by
  have hz : natSeq (fun _ => 0) = 0 := by
    simp only [natSeq, Nat.cast_zero]
    exact map_zero sample
  rw [← hz]
  exact natSeq_ne (fun n => (hf n).ne')

/-- Multiplication by a nonzero sequence preserves independent translates. -/
theorem independent_product {ι : Type} (F : Subfield Scalar) {x : ι → Scalar}
    (h : LinearIndependent F x) {v : Scalar} (hv : v ≠ 0) :
    LinearIndependent F (fun i => v * x i) := by
  let f := LinearMap.mulLeft F v
  have hf : Function.Injective f := fun _ _ he => mul_left_cancel₀ hv he
  exact h.map' f (LinearMap.ker_eq_bot.mpr hf)

/-- The states become independent even allowing coefficients in the clock field. -/
theorem Stream.tail_independent {d : ℕ} (S : Stream d) (hc : SyracuseAmp.integer_cover) :
    ∃ b : ℕ, LinearIndependent (clockField S.u) (fun i : ℕ => natSeq (S.x (b+i))) := by
  let F := clockField S.u
  let z := natSeq (fun n => 3 ^ S.g n)
  let T := LinearMap.mulLeft F z
  have free : ∀ v : Scalar, v ≠ 0 → LinearIndependent F (fun i : ℕ => (T ^ i) v) := by
    intro v hv
    have hm (i : ℕ) : (T ^ i) v = v * z ^ i := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ', Module.End.mul_apply, ih, pow_succ]
        change z * (v * z ^ i) = v * (z ^ i * z)
        ac_rfl
    simp_rw [hm]
    exact independent_product F (ternary_independent hc S.g S.u S.C S.hg S.hu) hv
  let a : Fin d → F := fun i =>
    ⟨natSeq (fun n => 2 ^ S.u i n), Subfield.subset_closure ⟨i, rfl⟩⟩
  have ha (i : Fin d) : a i ≠ 0 := by
    intro he
    exact positive_scalar (f := fun n => 2 ^ S.u i n) (fun _ => by positivity)
      (congrArg (fun x : F => (x : Scalar)) he)
  apply independent_tail T free a (fun i => natSeq (S.M i)) S.w
    (fun i => natSeq (S.x i)) ha S.inj
  intro i
  change natSeq (fun n => 2 ^ S.u (S.w i) n) * natSeq (S.x (i+1)) =
    natSeq (fun n => 3 ^ S.g n) * natSeq (S.x i) + natSeq (S.M (S.w i))
  rw [← natSeq_mul, ← natSeq_mul, ← natSeq_add]
  exact Germ.coe_eq.mpr ((S.step i).mono fun n hn => congrArg Nat.cast hn)

end

end SyracuseVocab

/-!
# Basis selection for finite families with ordered weights
-/

set_option autoImplicit false

namespace SyracuseQuotient

open scoped BigOperators

/-- One independent subfamily spans the original family at every weight threshold. -/
theorem exists_threshold_basis {ι M : Type} [AddCommGroup M] [Module ℚ M]
    (s : Finset ι) (v : ι → M) (w : ι → ℕ) :
    ∃ b : Finset ι, b ⊆ s ∧ LinearIndependent ℚ (fun i : b => v i) ∧
      ∀ j : ℕ, Submodule.span ℚ (v '' {i | i ∈ b ∧ j ≤ w i}) =
        Submodule.span ℚ (v '' {i | i ∈ s ∧ j ≤ w i}) := by
  classical
  refine Finset.strongInductionOn s ?_
  intro s ih
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨∅, Finset.Subset.rfl, linearIndependent_empty_type, fun _ => rfl⟩
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image s w hs
  obtain ⟨b₀, hb₀, hli₀, hspan₀⟩ := ih (s.erase a) (Finset.erase_ssubset ha)
  obtain ⟨b, hkeep, hbound, hli, hav⟩ :
      ∃ b : Finset ι, b₀ ⊆ b ∧ b ⊆ insert a b₀ ∧
        LinearIndependent ℚ (fun i : b => v i) ∧ v a ∈ Submodule.span ℚ (v '' (b : Set ι)) := by
    by_cases hv : v a ∈ Submodule.span ℚ (v '' (b₀ : Set ι))
    · exact ⟨b₀, Finset.Subset.rfl, Finset.subset_insert _ _, hli₀, hv⟩
    · have hn : a ∉ (b₀ : Set ι) := fun h => Finset.notMem_erase a s (hb₀ h)
      refine ⟨insert a b₀, Finset.subset_insert _ _, Finset.Subset.rfl, ?_, ?_⟩
      · change LinearIndepOn ℚ v ((insert a b₀ : Finset ι) : Set ι)
        rw [Finset.coe_insert]
        exact (linearIndepOn_insert hn).mpr ⟨hli₀, hv⟩
      · exact Submodule.subset_span ⟨a, Finset.mem_insert_self _ _, rfl⟩
  have hb : b ⊆ s :=
    hbound.trans (Finset.insert_subset ha (hb₀.trans (Finset.erase_subset _ _)))
  refine ⟨b, hb, hli, fun j => le_antisymm (Submodule.span_mono ?_) ?_⟩
  · exact Set.image_mono fun i hi => ⟨hb hi.1, hi.2⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, ⟨hi, hj⟩, rfl⟩
    rcases eq_or_ne i a with rfl | hne
    · have hsub : (b : Set ι) ⊆ {k | k ∈ b ∧ j ≤ w k} :=
        fun k hk => ⟨hk, hj.trans (hmin k (hb hk))⟩
      exact (Submodule.span_mono (Set.image_mono hsub)) hav
    · have hv : v i ∈ Submodule.span ℚ (v '' {k | k ∈ s.erase a ∧ j ≤ w k}) :=
        Submodule.subset_span ⟨i, ⟨Finset.mem_erase.mpr ⟨hne, hi⟩, hj⟩, rfl⟩
      rw [← hspan₀ j] at hv
      have hsub : {k | k ∈ b₀ ∧ j ≤ w k} ⊆ {k | k ∈ b ∧ j ≤ w k} :=
        fun _ hk => ⟨hkeep hk.1, hk.2⟩
      exact (Submodule.span_mono (Set.image_mono hsub)) hv

/-- The threshold span of an independent family has dimension equal to its threshold count. -/
private theorem threshold_finrank {ι M : Type} [AddCommGroup M] [Module ℚ M]
    (b : Finset ι) (v : ι → M) (w : ι → ℕ)
    (hli : LinearIndependent ℚ (fun i : b => v i)) (i : ℕ) :
    Module.finrank ℚ (Submodule.span ℚ (v '' {j | j ∈ b ∧ i ≤ w j})) =
      (b.filter fun j => i ≤ w j).card := by
  let t := b.filter fun j => i ≤ w j
  let f (j : t) : b := ⟨j, Finset.filter_subset _ _ j.property⟩
  have hf : Function.Injective f :=
    fun _ _ h => Subtype.ext (congrArg (fun j : b => (j : ι)) h)
  have ht : LinearIndependent ℚ (fun j : t => v j) := hli.comp f hf
  have hset : Set.range (fun j : t => v j) = v '' {j | j ∈ b ∧ i ≤ w j} := by
    ext x
    constructor
    · rintro ⟨⟨j, hj⟩, rfl⟩
      exact ⟨j, Finset.mem_filter.mp hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, Finset.mem_filter.mpr hj⟩, rfl⟩
  rw [← hset]
  simpa only [Fintype.card_coe] using finrank_span_eq_card ht

/-- A sum of monotone weights is a sum of their successive differences over thresholds. -/
private theorem sum_threshold_weights {ι : Type} (s : Finset ι) (w : ι → ℕ)
    (F : ℕ → ℕ) (hF : Monotone F) (hF₀ : F 0 = 0)
    (B : ℕ) (hB : ∀ j ∈ s, w j ≤ B) :
    (∑ j ∈ s, F (w j)) =
      ∑ i ∈ Finset.range B, (s.filter fun j => i + 1 ≤ w j).card * (F (i + 1) - F i) := by
  have htel (a : ℕ) : (∑ i ∈ Finset.range a, (F (i + 1) - F i)) = F a := by
    induction a with
    | zero => simpa using hF₀.symm
    | succ a ih =>
      rw [Finset.sum_range_succ, ih]
      have hle : F a ≤ F (a + 1) := hF (Nat.le_succ _)
      omega
  have hsplit (a : ℕ) (ha : a ≤ B) :
      F a = ∑ i ∈ Finset.range B, if i + 1 ≤ a then F (i + 1) - F i else 0 := by
    rw [← Finset.sum_filter]
    have hf : (Finset.range B).filter (fun i => i + 1 ≤ a) = Finset.range a := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hf, htel]
  calc
    _ = ∑ j ∈ s, ∑ i ∈ Finset.range B, if i + 1 ≤ w j then F (i + 1) - F i else 0 :=
      Finset.sum_congr rfl fun j hj => hsplit (w j) (hB j hj)
    _ = ∑ i ∈ Finset.range B, ∑ j ∈ s, if i + 1 ≤ w j then F (i + 1) - F i else 0 :=
      Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]

/-- A threshold basis dominates any family whose threshold counts fit the corresponding spans. -/
theorem weighted_threshold_basis_le {ι M β : Type} [AddCommGroup M] [Module ℚ M] [Fintype β]
    (s b : Finset ι) (v : ι → M) (w : ι → ℕ) (hb : b ⊆ s)
    (hli : LinearIndependent ℚ (fun i : b => v i))
    (hs : ∀ i : ℕ, Submodule.span ℚ (v '' {j | j ∈ b ∧ i ≤ w j}) =
      Submodule.span ℚ (v '' {j | j ∈ s ∧ i ≤ w j}))
    (l : β → ℕ) (hr : ∀ i : ℕ, 0 < i →
      Fintype.card {j : β // i ≤ l j} ≤ Module.finrank ℚ (Submodule.span ℚ (v '' {j | j ∈ s ∧ i ≤ w j})))
    (N : ℕ → ℕ) (hN : Monotone N) (hN₀ : N 0 = 0) :
    (∑ j ∈ b, N (w j)) ≥ ∑ j : β, N (l j) := by
  let B := max (s.sup w) (Finset.univ.sup l)
  have hbw (j : ι) (hj : j ∈ b) : w j ≤ B :=
    (Finset.le_sup (hb hj)).trans (le_max_left _ _)
  have hbl (j : β) (hj : j ∈ Finset.univ) : l j ≤ B :=
    (Finset.le_sup hj).trans (le_max_right _ _)
  rw [sum_threshold_weights b w N hN hN₀ B hbw,
    sum_threshold_weights Finset.univ l N hN hN₀ B hbl]
  refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ ?_
  rw [← Fintype.card_subtype, ← threshold_finrank b v w hli, hs]
  exact hr _ (Nat.succ_pos _)

end SyracuseQuotient

/-!
# Independent translates over a clock field

A family independent over a subfield can be multiplied by a rational
basis inside that field without losing rational rank.
-/

set_option autoImplicit false

namespace SyracuseVocab

open Filter SyracuseRotation SyracuseQuotient Module Submodule

noncomputable section

/-- Multiplying by an independent list from the ground field separates all coefficients. -/
theorem grid_independent {ι κ : Type} [Fintype ι] [Fintype κ]
    (F : Subfield Scalar) (x : ι → Scalar) (v : κ → Scalar)
    (hx : LinearIndependent F x) (hv : LinearIndependent ℚ v) (hm : ∀ j, v j ∈ F) :
    LinearIndependent ℚ (fun a : ι × κ => v a.2 * x a.1) := by
  let y (j : κ) : F := ⟨v j, hm j⟩
  have hv' : LinearIndependent ℚ y := by
    let f : F →ₗ[ℚ] Scalar := F.subtype.toRatLinearMap
    exact LinearIndependent.of_comp f (show LinearIndependent ℚ (f ∘ y) from hv)
  rw [Fintype.linearIndependent_iff] at hx hv' ⊢
  intro c hc
  rw [Fintype.sum_prod_type] at hc
  let z (i : ι) : F := ∑ j : κ, c (i,j) • y j
  have hz : ∑ i, z i • x i = 0 := by
    simp only [z, Finset.sum_smul, smul_assoc]
    exact hc
  exact fun i => hv' (fun j => c (i.1,j)) (hx _ hz i.1) i.2

/-- A sublist of the monomials forms a basis of the given box. -/
theorem mono_basis {ι : Type} [Fintype ι] (u : ι → ℕ → ℕ) (k : ℕ) :
    ∃ b : Finset (Powers ι k), LinearIndependent ℚ (fun j : b => mono u j.val) ∧
      Fintype.card b = dimBox u k := by
  classical
  let v := fun e : Powers ι k => mono u e
  obtain ⟨b,_,hi,h⟩ := exists_threshold_basis Finset.univ v (fun _ => 0)
  have he : Set.range (fun j : b => v j.val) = v '' (b : Set (Powers ι k)) := by
    ext t
    exact ⟨by rintro ⟨j,rfl⟩; exact ⟨j.val,j.property,rfl⟩,
      by rintro ⟨j,hj,rfl⟩; exact ⟨⟨j,hj⟩,rfl⟩⟩
  have hs : span ℚ (v '' (b : Set (Powers ι k))) = box u k := by
    have h₀ := h 0
    simp only [le_refl, and_true, Finset.mem_univ, Set.ofPred_true, Set.image_univ] at h₀
    exact h₀
  refine ⟨b,hi,?_⟩
  rw [← finrank_span_eq_card hi, he, hs]
  rfl

/-- All translated vectors inside a finite subspace give a lower bound on its dimension. -/
theorem grid_rank {ι κ : Type} [Fintype ι] [Fintype κ]
    (F : Subfield Scalar) (x : ι → Scalar) (u : κ → ℕ → ℕ) (k : ℕ)
    (hx : LinearIndependent F x)
    (hu : ∀ j : Powers κ k, mono u j ∈ F)
    (W : Submodule ℚ Scalar) [FiniteDimensional ℚ W]
    (hw : ∀ i, ∀ j : Powers κ k, mono u j * x i ∈ W) :
    Fintype.card ι * dimBox u k ≤ finrank ℚ W := by
  obtain ⟨b,hi,hb⟩ := mono_basis u k
  have hl := grid_independent F x (fun j : b => mono u j.val) hx hi (fun j => hu j.val)
  have hs : span ℚ (Set.range fun a : ι × b => mono u a.2.val * x a.1) ≤ W := by
    apply span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact hw _ _
  have hh := Submodule.finrank_mono hs
  rw [finrank_span_eq_card hl, Fintype.card_prod, hb] at hh
  exact hh

end

end SyracuseVocab

/-!
# A finite rectangle of terminal states and repeated offsets

At depth zero we use terminal states. At positive depths the real
place sees the offset, while the ternary place sees the current state.
-/

set_option autoImplicit false

namespace SyracuseVocab

open Filter SyracuseRotation SyracuseQuotient Module Submodule

noncomputable section

/-- One terminal state or one offset at a given stage. -/
abbrev Entry (d m T : ℕ) := Fin m ⊕ (Fin T × Fin d)

/-- The translating box shrinks at each step backwards. -/
abbrev Sample (d m T k : ℕ) :=
  Σ i : Fin (T+1), Fin m × Powers (Fin d) (k+T-i.val)

variable {d m T k : ℕ}

/-- Stage of a translated entry. -/
def stage (j : Sample d m T k) : ℕ := j.1.val

namespace Stream

variable (S : Stream d) (b : ℕ)

/-- The sampled state at a given stage and on a given track. -/
def state (T i j n : ℕ) := 3 ^ (i*S.g n) * S.x (b+(T-i+j)) n

/-- Untranslated real coordinate at a specified stage. -/
def source (T i j n : ℕ) : ℕ :=
  if i = 0 then S.x (b+(T+j)) n
  else 3 ^ ((i-1)*S.g n) * S.M (S.w (b+(T-i+j))) n

/-- Index of the underlying terminal state or offset, identifying duplicate occurrences. -/
def key (j : Sample d m T k) : Entry d m T :=
  if h : j.1.val = 0 then .inl j.2.1
  else .inr (⟨j.1.val-1,by omega⟩, S.w (b+(T-j.1.val+j.2.1.val)))

/-- Remove the degree of every occurrence of a dyadic monomial. -/
def shift (j : Sample d m T k) (n : ℕ) := degree S.u j.2.2 n

/-- Positive real coordinate. -/
def left (j : Sample d m T k) (n : ℕ) :=
  2 ^ S.shift j n * S.source b T j.1.val j.2.1.val n

/-- Positive ternary coordinate. -/
def right (j : Sample d m T k) (n : ℕ) :=
  2 ^ S.shift j n * S.state b T j.1.val j.2.1.val n

/-- Real coordinate in the space of germs. -/
def realVec (j : Sample d m T k) : Scalar := natSeq (S.left b j)

/-- Ternary coordinate in the space of germs. -/
def primeVec (j : Sample d m T k) : Scalar := natSeq (S.right b j)

/-- Real coordinates do not vanish. -/
theorem left_pos (j : Sample d m T k) (n : ℕ) : 0 < S.left b j n := by
  apply Nat.mul_pos (by positivity : 0 < 2 ^ S.shift j n)
  unfold source
  split
  · exact S.hx _ _
  · exact Nat.mul_pos (by positivity) (S.pos _ _)

/-- Natural and integer evaluation give the same ternary vector. -/
theorem prime_eq (j : Sample d m T k) :
    intSeq (fun n => (S.right b j n : ℤ)) = S.primeVec b j := by
  simp only [primeVec, intSeq, natSeq, Int.cast_natCast]

/-- Every selected real entry has its dyadic multiplier. -/
theorem left_dvd (j : Sample d m T k) (n : ℕ) : 2 ^ S.shift j n ∣ S.left b j n :=
  dvd_mul_right _ _

/-- Every selected ternary entry carries the full stage power. -/
theorem right_dvd (j : Sample d m T k) (n : ℕ) :
    (3 : ℤ) ^ (stage j * S.g n) ∣ (S.right b j n : ℤ) := by
  have h : (3 : ℕ) ^ (stage j * S.g n) ∣ S.right b j n :=
    dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  exact_mod_cast h

/-- Real vector as a monomial translate. -/
theorem real_eq (j : Sample d m T k) :
    S.realVec b j = mono S.u j.2.2 * natSeq (S.source b T j.1.val j.2.1.val) :=
  natSeq_mul _ _

/-- Ternary vector as a monomial translate. -/
theorem translated (j : Sample d m T k) :
    S.primeVec b j = mono S.u j.2.2 * natSeq (S.state b T j.1.val j.2.1.val) :=
  natSeq_mul _ _

end Stream

end

end SyracuseVocab

/-!
# Spans of the translated affine coordinates

At each positive level a state and an offset sum to a translated
state one level earlier. Independent states yield a full rectangle
of translates on every level.
-/

set_option autoImplicit false

namespace SyracuseVocab

open Filter SyracuseRotation SyracuseQuotient Module Submodule

noncomputable section

namespace Stream

variable {d m T k : ℕ} (S : Stream d) (b : ℕ)

/-- A backward equation at a positive stage. -/
theorem transfer (i j : ℕ) (hi : i < T) :
    natSeq (S.state b T (i+1) j) + natSeq (S.source b T (i+1) j) =
      natSeq (fun n => 2 ^ S.u (S.w (b+(T-(i+1)+j))) n) *
        natSeq (S.state b T i j) := by
  let a := b+(T-(i+1)+j)
  have ha : b+(T-i+j) = a+1 := by dsimp only [a]; omega
  rw [← natSeq_add, ← natSeq_mul]
  apply Germ.coe_eq.mpr
  filter_upwards [S.step a] with n hn
  apply congrArg Nat.cast
  simp only [state, source, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
    Nat.add_mul, one_mul, pow_add, ha]
  change 3 ^ (i * S.g n) * 3 ^ S.g n * S.x a n +
      3 ^ (i * S.g n) * S.M (S.w a) n =
    2 ^ S.u (S.w a) n * (3 ^ (i * S.g n) * S.x (a+1) n)
  rw [mul_left_comm (2 ^ _), hn]
  ring

/-- A coordinate at depth zero agrees at both places. At each positive depth
the sum of the two coordinates is a single earlier ternary observation. -/
theorem earlier (j : Sample d m T k) :
    S.realVec b j = S.primeVec b j ∨
      ∃ l : Sample d m T k, stage l < stage j ∧
        S.primeVec b j + S.realVec b j = S.primeVec b l := by
  rcases j with ⟨⟨_|i,hi⟩,j,e⟩
  · left
    rw [S.real_eq, S.translated]
    have h₀ : S.source b T 0 j.val = S.state b T 0 j.val := by
      funext n
      simp [source, state]
    rw [h₀]
  · right
    have h : i < T := by omega
    obtain ⟨e',he⟩ := mono_mul S.u e (S.w (b+(T-(i+1)+j.val)))
      (Q := k+T-i) (by change k+T-(i+1) < k+T-i; omega)
    refine ⟨⟨⟨i, by omega⟩,j,e'⟩, Nat.lt_succ_self i, ?_⟩
    rw [S.real_eq, S.translated, S.translated, ← mul_add, S.transfer b i j.val h,
      he, mul_assoc]

/-- Real and ternary prefixes generate the same rational subspace. -/
theorem prefix_span (i : ℕ) :
    span ℚ (S.realVec b '' {j : Sample d m T k | stage j ≤ i}) =
      span ℚ (S.primeVec b '' {j : Sample d m T k | stage j ≤ i}) := by
  let V := span ℚ (S.realVec b '' {j : Sample d m T k | stage j ≤ i})
  let W := span ℚ (S.primeVec b '' {j : Sample d m T k | stage j ≤ i})
  have real (j : Sample d m T k) (hj : stage j ≤ i) :
      S.realVec b j ∈ V := subset_span ⟨j,hj,rfl⟩
  have prime (j : Sample d m T k) (hj : stage j ≤ i) :
      S.primeVec b j ∈ W := subset_span ⟨j,hj,rfl⟩
  apply le_antisymm <;> apply span_le.mpr
  · rintro _ ⟨j,hj,rfl⟩
    rcases S.earlier b j with he|⟨l,hl,he⟩
    · exact he.symm ▸ prime j hj
    · rw [eq_sub_of_add_eq' he]
      exact W.sub_mem (prime l (hl.le.trans hj)) (prime j hj)
  · suffices ∀ n : ℕ, ∀ j : Sample d m T k, stage j ≤ i →
        stage j ≤ n → S.primeVec b j ∈ V by
      rintro _ ⟨j,hj,rfl⟩
      exact this i j hj hj
    intro n
    induction n with
    | zero =>
      intro j hj h
      rcases S.earlier b j with he|⟨l,hl,_⟩
      · exact he ▸ real j hj
      · omega
    | succ n ih =>
      intro j hj h
      rcases S.earlier b j with he|⟨l,hl,he⟩
      · exact he ▸ real j hj
      · rw [eq_sub_of_add_eq he]
        exact V.sub_mem (ih l (hl.le.trans hj) (by omega)) (real j hj)

/-- On each level, the smallest monomial box multiplies the full track rank. -/
theorem layer_rank (hb : LinearIndependent (clockField S.u)
    (fun i : ℕ => natSeq (S.x (b+i)))) (i : ℕ) (hi : i ≤ T) :
    m * dimBox S.u k ≤
      finrank ℚ (span ℚ (S.primeVec b '' {j : Sample d m T k | stage j = i})) := by
  classical
  let W := span ℚ (S.primeVec b '' {j : Sample d m T k | stage j = i})
  let : FiniteDimensional ℚ W := Module.Finite.span_of_finite ℚ (Set.toFinite _)
  let x := fun j : Fin m => natSeq (S.state b T i j.val)
  have hx : LinearIndependent (clockField S.u) x := by
    have hh := hb.comp (fun j : Fin m => T-i+j.val) (by
      intro j l he
      exact Fin.ext (Nat.add_left_cancel he))
    have he (j : Fin m) : x j = natSeq (fun n => 3 ^ (i*S.g n)) *
        natSeq (S.x (b+(T-i+j.val))) := natSeq_mul _ _
    simp_rw [show x = _ from funext he]
    exact independent_product _ hh (positive_scalar (fun n => by positivity))
  refine le_trans (by rw [Fintype.card_fin]) (grid_rank (clockField S.u) x S.u k hx
    (mono_mem_clockField S.u) W ?_)
  intro j e
  obtain ⟨e',he⟩ := mono_lift S.u e (Q := k+T-i) (by omega)
  refine subset_span ⟨⟨⟨i,by omega⟩,j,e'⟩,rfl,?_⟩
  rw [S.translated, he]

end Stream

end

end SyracuseVocab

/-!
# Real costs in a comparison window

Each terminal state or offset is translated by at most one box worth
of independent monomials. The real product pays for the underlying
entries and their ternary depths after the dyadic factors are removed.
-/

set_option autoImplicit false

namespace SyracuseVocab.Stream

open SyracuseQuotient Module Submodule
open scoped BigOperators

variable {d m T k : ℕ}

/-- The integer represented by a terminal-state or offset label. -/
private def keyedSource (S : Stream d) (b : ℕ) (n : ℕ) : Entry d m T → ℕ
  | .inl i => S.x (b+(T+i.val)) n
  | .inr (i, a) => 3^(i.val*S.g n) * S.M a n

/-- The label determines the unshifted real coordinate. -/
private theorem source_eq_key (S : Stream d) (b : ℕ) (j : Sample d m T k) (n : ℕ) :
    S.source b T j.1.val j.2.1.val n = keyedSource S b n (S.key b j) := by
  by_cases hj : j.1.val = 0 <;> simp [source, key, hj, keyedSource]

/-- Cost coefficient of a terminal state or an offset after removing its depth. -/
private def entryCost (S : Stream d) (b : ℕ) : Entry d m T → ℕ
  | .inl _ => ((S.h+b)+T+m)
  | .inr _ => S.C

/-- An unshifted real entry pays its depth and the cost of its label. -/
private theorem source_cost (S : Stream d) (b : ℕ) (j : Sample d m T k) (n : ℕ) :
    S.source b T j.1.val j.2.1.val n ≤
      3^((stage j-1)*S.g n) * 2^(entryCost S b (S.key b j)*S.g n) := by
  by_cases hj : j.1.val = 0
  · have ht : S.h+(b+(T+j.2.1.val)) ≤ (S.h+b)+T+m := by have := j.2.1.isLt; omega
    have hs := (S.bound (b+(T+j.2.1.val)) n).trans
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.mul_le_mul_right (S.g n) ht))
    simpa [source, key, stage, hj, entryCost] using hs
  · simp only [source, key, hj, if_false, stage, entryCost]
    exact Nat.mul_le_mul_left _ (S.hM _ n)

/-- Each terminal state or offset contributes at most one box dimension. -/
private theorem key_card (S : Stream d) (b : ℕ) (B : Finset (Sample d m T k))
    (hi : LinearIndependent ℚ (fun j : B => S.realVec b j.val)) (s : Entry d m T) :
    (B.filter fun j => S.key b j = s).card ≤ dimBox S.u (k+T) := by
  classical
  let fiber := B.filter fun j => S.key b j = s
  let embed (j : fiber) : B := ⟨j.val, (Finset.mem_filter.mp j.property).1⟩
  have hinj : Function.Injective embed := by
    intro i j h
    exact Subtype.ext (congrArg (fun a : B => a.val) h)
  let M := box S.u (k+T)
  let f (j : fiber) : M := ⟨mono S.u j.val.2.2, by
    obtain ⟨e, he⟩ := mono_lift S.u j.val.2.2 (Nat.sub_le (k+T) j.val.1.val)
    exact subset_span ⟨e, he⟩⟩
  let g : M →ₗ[ℚ] Scalar :=
    (LinearMap.mulRight ℚ (natSeq (fun n => keyedSource S b n s))).comp M.subtype
  have heq : g ∘ f = fun j => S.realVec b (embed j).val := by
    funext j
    change mono S.u j.val.2.2 * natSeq (fun n => keyedSource S b n s) = S.realVec b j.val
    rw [S.real_eq]
    have hs : S.key b j.val = s := (Finset.mem_filter.mp j.property).2
    apply congrArg (fun x : Scalar => mono S.u j.val.2.2 * x)
    apply congrArg natSeq
    funext n
    rw [source_eq_key, hs]
  have hg : LinearIndependent ℚ (g ∘ f) := by rw [heq]; exact hi.comp embed hinj
  have hf : LinearIndependent ℚ f := LinearIndependent.of_comp g hg
  have hc := hf.fintype_card_le_finrank
  change fiber.card ≤ finrank ℚ M
  simpa only [Fintype.card_coe] using hc

/-- Counting the two kinds of labels bounds the sum of the independent entry costs. -/
private theorem cost_sum (S : Stream d) (b : ℕ) (B : Finset (Sample d m T k))
    (hi : LinearIndependent ℚ (fun j : B => S.realVec b j.val)) :
    (∑ j : B, entryCost S b (S.key b j.val)) ≤
      (m*dimBox S.u (k+T))*((S.h+b)+T+m)+(T*d*dimBox S.u (k+T))*S.C := by
  classical
  let f : Entry d m T → ℕ := entryCost S b
  change (∑ j : B, f (S.key b j.val)) ≤ _
  rw [Finset.sum_coe_sort B (fun j : Sample d m T k => f (S.key b j)),
    ← Finset.sum_fiberwise' B (fun j : Sample d m T k => S.key b j) f]
  simp only [Finset.sum_const, nsmul_eq_mul]
  calc
    _ ≤ ∑ s : Entry d m T, dimBox S.u (k+T)*f s :=
      Finset.sum_le_sum fun s _ => Nat.mul_le_mul_right _ (key_card S b B hi s)
    _ = _ := by
      simp only [Fintype.sum_sum_type, f, entryCost, Finset.sum_const, nsmul_eq_mul,
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_id]
      ring

/-- The real product pays one depth per selected entry and its share of the window cost. -/
theorem real_cost {d m T k : ℕ} (S : Stream d) (b : ℕ) (B : Finset (Sample d m T k))
    (hi : LinearIndependent ℚ (fun j : B => S.realVec b j.val)) (n : ℕ) :
    (∏ j : B, S.left b j.val n) ≤
      (∏ j : B, 2^S.shift j.val n) *
        (3^(∑ j : B, (stage j.val - 1)*S.g n) *
          2^(((m*dimBox S.u (k+T))*((S.h+b)+T+m)+(T*d*dimBox S.u (k+T))*S.C)*S.g n)) := by
  simp only [left, Finset.prod_mul_distrib]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ (∏ j : B, 3^((stage j.val-1)*S.g n) * 2^(entryCost S b (S.key b j.val)*S.g n)) :=
      Finset.prod_le_prod' fun j _ => source_cost S b j.val n
    _ = 3^(∑ j : B, (stage j.val-1)*S.g n) *
        2^((∑ j : B, entryCost S b (S.key b j.val))*S.g n) := by
      simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (cost_sum S b B hi)))

/-- Each real coordinate has a uniform exponential bound in the block length. -/
theorem left_bound {d m T k : ℕ} (S : Stream d) (b : ℕ) :
    ∃ U : ℕ, ∀ j : Sample d m T k, ∀ n, S.left b j n ≤ 2^(U*S.g n) := by
  let A := d*((k+T)*S.C)
  let H := 2*T+(((S.h+b)+T+m)+S.C)
  refine ⟨A+H, fun j n => ?_⟩
  have hd : S.shift j n ≤ A*S.g n := by
    calc
      _ ≤ d*((k+T-j.1.val)*(S.C*S.g n)) := by
        simpa only [shift, Fintype.card_fin] using
          degree_le S.u j.2.2 n (S.C*S.g n) (fun i => S.hu i n)
      _ ≤ d*((k+T)*(S.C*S.g n)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
      _ = _ := by dsimp only [A]; ring
  have hstage : stage j-1 ≤ T :=
    (Nat.sub_le _ _).trans (Nat.le_of_lt_succ j.1.isLt)
  have hentry : entryCost S b (S.key b j) ≤ ((S.h+b)+T+m)+S.C := by
    cases S.key b j <;> simp only [entryCost] <;> omega
  have hs : S.source b T j.1.val j.2.1.val n ≤ 2^(H*S.g n) := by
    calc
      _ ≤ 3^((stage j-1)*S.g n)*2^(entryCost S b (S.key b j)*S.g n) := source_cost S b j n
      _ ≤ 4^((stage j-1)*S.g n)*2^(entryCost S b (S.key b j)*S.g n) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : (3 : ℕ) ≤ 4) _)
      _ = 2^((2*(stage j-1)+entryCost S b (S.key b j))*S.g n) := by
        rw [show (4 : ℕ) = 2^2 by decide, ← pow_mul, ← pow_add]
        congr 1
        ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_left 2 hstage) hentry))
  unfold left
  exact (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hd) hs).trans_eq (by
    rw [← pow_add]
    congr 1
    ring)

end SyracuseVocab.Stream

/-!
# Shifted weights for paired bases

The prefix and tail overlap at the current level. A lower bound on that
overlap gives a surplus after the weights of the prefix basis are shifted.
-/

set_option autoImplicit false

namespace SyracuseVocab

open Module Submodule SyracuseQuotient

/-- Restricting a family to selected indices gives its image on those indices. -/
private theorem selected_range {ι M : Type} (b : Finset ι) (v : ι → M) :
    Set.range (fun j : b => v j.val) = v '' (b : Set ι) := by
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j.val, j.property, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, hj⟩, rfl⟩

/-- The dimension of a restricted independent family counts its selected indices. -/
private theorem selected_prefix_rank {ι M : Type} [Fintype ι] [AddCommGroup M] [Module ℚ M]
    (b : Finset ι) (v : ι → M) (w : ι → ℕ) (i : ℕ)
    (hi : LinearIndependent ℚ (fun j : b => v j.val)) :
    finrank ℚ (span ℚ (v '' {j | j ∈ b ∧ w j ≤ i})) =
      Fintype.card {j : b // w j.val ≤ i} := by
  let f (j : {j : b // w j.val ≤ i}) := v j.val.val
  have hr : Set.range f = v '' {j | j ∈ b ∧ w j ≤ i} := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨j.val.val, ⟨j.val.property, j.property⟩, rfl⟩
    · rintro ⟨j, ⟨hj, hp⟩, rfl⟩
      exact ⟨⟨⟨j, hj⟩, hp⟩, rfl⟩
  rw [← hr]
  exact finrank_span_eq_card (hi.comp Subtype.val Subtype.val_injective)

/-- The current level is contained in both the prefix and tail spans. -/
private theorem tail_rank_add_prefix {ι M : Type} [Fintype ι] [AddCommGroup M] [Module ℚ M]
    (w : ι → ℕ) (z : ι → M) (i D : ℕ)
    (hd : D ≤ finrank ℚ (span ℚ (z '' {j | w j = i}))) :
    finrank ℚ (span ℚ (Set.range z))+D ≤
      finrank ℚ (span ℚ (z '' {j | w j ≤ i})) +
        finrank ℚ (span ℚ (z '' {j | i ≤ w j})) := by
  let P := span ℚ (z '' {j | w j ≤ i})
  let Q := span ℚ (z '' {j | i ≤ w j})
  have hjoin : P ⊔ Q = span ℚ (Set.range z) := by
    dsimp only [P, Q]
    rw [← span_union, ← Set.image_union]
    have he : {j | w j ≤ i} ∪ {j | i ≤ w j} = Set.univ := by
      exact Set.eq_univ_of_forall fun j => le_total (w j) i
    rw [he, Set.image_univ]
  have hmeet : span ℚ (z '' {j | w j = i}) ≤ P ⊓ Q := by
    refine le_inf ?_ ?_
    · exact span_mono (Set.image_mono fun _ hj => (show w _ = i from hj).le)
    · exact span_mono (Set.image_mono fun _ hj => (show w _ = i from hj).ge)
  let : Module.Finite ℚ P := Module.Finite.span_of_finite _ ((Set.toFinite _).image _)
  let : Module.Finite ℚ Q := Module.Finite.span_of_finite _ ((Set.toFinite _).image _)
  have hdim := finrank_sup_add_finrank_inf_eq P Q
  rw [hjoin] at hdim
  exact (Nat.add_le_add_left (hd.trans (finrank_mono hmeet)) _).trans_eq hdim

/-- A basis ordered by prefixes and a basis ordered by tails satisfy the shifted weight bound. -/
theorem shifted_bases {ι M : Type} [Fintype ι] [AddCommGroup M] [Module ℚ M] {T D : ℕ}
    (w : ι → ℕ) (v z : ι → M) (hw : ∀ j, w j ≤ T)
    (hspan : ∀ i : ℕ, span ℚ (v '' {j | w j ≤ i}) = span ℚ (z '' {j | w j ≤ i}))
    (hd : ∀ i : ℕ, 0 < i → i ≤ T → D ≤ finrank ℚ (span ℚ (z '' {j | w j = i}))) :
    ∃ b a : Finset ι, LinearIndependent ℚ (fun j : b => v j.val) ∧
      LinearIndependent ℚ (fun j : a => z j.val) ∧
      (∀ j, z j ∈ span ℚ (Set.range (fun i : b => v i.val))) ∧
      Fintype.card a = Fintype.card b ∧
      ∀ g : ℕ, (∑ j : b, (w j.val-1)*g)+D*(T*g) ≤ ∑ j : a, w j.val*g := by
  classical
  obtain ⟨b, _, hib, hbflag⟩ := exists_threshold_basis Finset.univ v (fun j => T-w j)
  obtain ⟨a, ha, hia, haflag⟩ := exists_threshold_basis Finset.univ z w
  have hall : span ℚ (Set.range v) = span ℚ (Set.range z) := by
    have he : {j | w j ≤ T} = Set.univ := Set.eq_univ_of_forall hw
    simpa only [he, Set.image_univ] using hspan T
  have hbfull : span ℚ (Set.range (fun j : b => v j.val)) = span ℚ (Set.range z) := by
    rw [selected_range, ← hall]
    simpa only [Nat.zero_le, and_true, Finset.mem_univ, Set.ofPred_true,
      Finset.setOfPred_mem, Set.image_univ]
      using hbflag 0
  have hafull : span ℚ (Set.range (fun j : a => z j.val)) = span ℚ (Set.range z) := by
    rw [selected_range]
    simpa only [Nat.zero_le, and_true, Finset.mem_univ, Set.ofPred_true,
      Finset.setOfPred_mem, Set.image_univ]
      using haflag 0
  have hcard : Fintype.card a = Fintype.card b := by
    rw [← finrank_span_eq_card hia, hafull, ← hbfull, finrank_span_eq_card hib]
  have hfullcard : finrank ℚ (span ℚ (Set.range z)) = Fintype.card b := by
    rw [← hbfull, finrank_span_eq_card hib]
  have hprefix (i : ℕ) (hi : i ≤ T) :
      span ℚ (v '' {j | j ∈ b ∧ w j ≤ i}) = span ℚ (z '' {j | w j ≤ i}) := by
    have hcut (j : ι) : T-i ≤ T-w j ↔ w j ≤ i := by
      have hj := hw j
      omega
    have hh : span ℚ (v '' {j | j ∈ b ∧ w j ≤ i}) =
        span ℚ (v '' {j | w j ≤ i}) := by
      simpa only [hcut, Finset.mem_univ, true_and] using hbflag (T-i)
    exact hh.trans (hspan i)
  let weight : b ⊕ Fin D → ℕ := Sum.elim (fun j => w j.val-1) (fun _ => T)
  have hrank (i : ℕ) (hi : 0 < i) :
      Fintype.card {j : b ⊕ Fin D // i ≤ weight j} ≤
        finrank ℚ (span ℚ (z '' {j | j ∈ Finset.univ ∧ i ≤ w j})) := by
    by_cases hit : i ≤ T
    · let P := span ℚ (z '' {j | w j ≤ i})
      let Q := span ℚ (z '' {j | i ≤ w j})
      have hpcard : finrank ℚ P = Fintype.card {j : b // w j.val ≤ i} := by
        have he := congrArg (fun U : Submodule ℚ M => finrank ℚ U) (hprefix i hit)
        exact he.symm.trans (selected_prefix_rank b v w i hib)
      have hcompl : Fintype.card {j : b // i ≤ w j.val-1} =
          Fintype.card b - finrank ℚ P := by
        rw [hpcard, ← Fintype.card_subtype_compl]
        exact Fintype.card_congr (Equiv.subtypeEquivRight (fun j => by omega))
      have hple : finrank ℚ P ≤ Fintype.card b := by
        rw [hpcard]
        exact Fintype.card_subtype_le _
      have hdim : Fintype.card b+D ≤ finrank ℚ P + finrank ℚ Q := by
        simpa only [hfullcard] using tail_rank_add_prefix w z i D (hd i hi hit)
      have hcount : Fintype.card {j : b ⊕ Fin D // i ≤ weight j} =
          Fintype.card {j : b // i ≤ w j.val-1}+D := by
        rw [Fintype.card_congr (Equiv.subtypeSum (p := fun j => i ≤ weight j)), Fintype.card_sum]
        change Fintype.card {j : b // i ≤ w j.val-1} + Fintype.card {j : Fin D // i ≤ T} = _
        simp [hit]
      have hq : span ℚ (z '' {j | j ∈ Finset.univ ∧ i ≤ w j}) = Q := by
        simp [Q]
      rw [congrArg (fun U : Submodule ℚ M => finrank ℚ U) hq, hcount, hcompl]
      omega
    · let : IsEmpty {j : b ⊕ Fin D // i ≤ weight j} := ⟨fun j => hit (j.property.trans (by
          rcases j.val with j | j
          · exact (Nat.sub_le _ _).trans (hw j.val)
          · exact le_rfl))⟩
      simp
  refine ⟨b, a, hib, hia, fun j => hbfull.symm ▸ subset_span (Set.mem_range_self j),
    hcard, ?_⟩
  intro g
  have hwgt := weighted_threshold_basis_le Finset.univ a z w ha hia haflag weight hrank
    (fun i => i*g) (fun _ _ hij => Nat.mul_le_mul_right _ hij) (by simp)
  rw [Fintype.sum_sum_type, ← Finset.sum_coe_sort a (fun j : ι => w j*g)] at hwgt
  simpa [weight, nsmul_eq_mul] using hwgt

end SyracuseVocab

/-!
# The arithmetic contradiction for a comparison window

The number of tracks and the length of a window can be chosen
before the comparison. A subsequent power absorbs the remaining
height factor.
-/

set_option autoImplicit false

namespace SyracuseVocab

open Filter SyracuseRotation

/-- There are positive track and window sizes with a strict margin in the exponent. -/
private theorem window_parameters (d h C : ℕ) :
    ∃ m T : ℕ, 0 < m ∧ 0 < T ∧ 7*(m*(h+T+m)+T*d*C) < 9*m*T := by
  let m := 7*d*C+1
  let T := 7*(h+m)+1
  have hm : 0 < m := by dsimp only [m]; omega
  have ht : 0 < T := by dsimp only [T]; omega
  have hmC : 7*d*C ≤ m := by dsimp only [m]; omega
  have ht' : 7*(h+m) < T := by dsimp only [T]; omega
  have hp : m*(7*(h+m)) < m*T := Nat.mul_lt_mul_of_pos_left ht' hm
  have hq : T*(7*d*C) ≤ T*m := Nat.mul_le_mul_left _ hmC
  refine ⟨m, T, hm, ht, ?_⟩
  calc
    _ = m*(7*(h+m)) + 7*(m*T) + T*(7*d*C) := by ring
    _ < m*T + 7*(m*T) + T*m := Nat.add_lt_add_of_lt_of_le (Nat.add_lt_add_right hp _) hq
    _ = _ := by ring

/-- A window comparison at every positive power is incompatible with the track and offset counts. -/
theorem window_absurd (d h C : ℕ) (g : ℕ → ℕ) (hg : ∀ n, n+1 ≤ g n)
    (hwin : ∀ m T : ℕ, 0 < m → 0 < T → ∃ b e U : ℕ, 0 < b ∧ 6*e ≤ 7*b ∧
      ∀ P : ℕ, 0 < P → ∃ q : ℕ, 0 < q ∧ ∀ᶠ n in along,
        (3^((m*b)*(T*g n)))^P ≤
          (2^(((m*e)*(h+T+m)+(T*d*e)*C)*g n))^P * 2^(U*g n) * q) : False := by
  obtain ⟨m, T, hm, ht, hmargin⟩ := window_parameters d h C
  obtain ⟨b, e, U, hb, he, hw⟩ := hwin m T hm ht
  let L := m*b*T
  let E := (m*e)*(h+T+m)+(T*d*e)*C
  have hgap : 2*E < 3*L := by
    have hgap' : 6*E < 9*L := calc
      _ = (6*e)*(m*(h+T+m)+T*d*C) := by dsimp only [E]; ring
      _ ≤ (7*b)*(m*(h+T+m)+T*d*C) := Nat.mul_le_mul_right _ he
      _ = b*(7*(m*(h+T+m)+T*d*C)) := by ring
      _ < b*(9*m*T) := Nat.mul_lt_mul_of_pos_left hmargin hb
      _ = _ := by dsimp only [L]; ring
    omega
  let P := 2*U+2
  have hP : 0 < P := by dsimp only [P]; omega
  obtain ⟨q, _, hineq⟩ := hw P hP
  have hlarge : ∀ᶠ n in along, q^2 ≤ n := along_le (eventually_ge_atTop _)
  obtain ⟨n, hn, hnq⟩ := (hineq.and hlarge).exists
  have hgpos : 0 < g n := (Nat.succ_pos n).trans_le (hg n)
  have hq : q^2 ≤ 2^(g n) :=
    (Nat.le_of_lt Nat.lt_two_pow_self).trans
      (Nat.pow_le_pow_right (by decide) (hnq.trans ((Nat.le_succ n).trans (hg n))))
  have hcompare : (3^(L*g n))^P ≤ (2^(E*g n))^P * 2^(U*g n) * q := by
    simpa only [L, E, mul_assoc] using hn
  have hleft : 2^((3*L*P)*g n) ≤ (3^(L*g n))^(P*2) := by
    simpa only [← pow_mul, mul_assoc, mul_left_comm, mul_comm] using
      Nat.pow_le_pow_left (by decide : (2 : ℕ)^3 ≤ 3^2) ((L*g n)*P)
  have hright : (3^(L*g n))^(P*2) ≤ 2^((2*E*P)*g n) * 2^((2*U)*g n) * q^2 := by
    simpa only [mul_pow, ← pow_mul, mul_assoc, mul_left_comm, mul_comm] using
      Nat.pow_le_pow_left hcompare 2
  have hupper : 2^((2*E*P)*g n) * 2^((2*U)*g n) * q^2 ≤ 2^((2*E*P+2*U+1)*g n) := by
    calc
      _ ≤ 2^((2*E*P)*g n) * 2^((2*U)*g n) * 2^(g n) := Nat.mul_le_mul_left _ hq
      _ = _ := by rw [← pow_add, ← pow_add, add_mul, add_mul, one_mul]
  have hstrict : 2*E*P+2*U+1 < 3*L*P := by
    calc
      _ < (2*E)*P+P := by
        rw [add_assoc]
        exact Nat.add_lt_add_left (by dsimp only [P]; omega) _
      _ = (2*E+1)*P := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hgap)
  exact (not_lt_of_ge (hleft.trans (hright.trans hupper)))
    (Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_right hstrict hgpos))

end SyracuseVocab

/-!
# Two tracks around a complete period

The inputs of block i carry index i+1 and its outputs carry index i.
The states and the offsets include the ternary multiplier for the
part of the lap already traversed backwards.
-/

set_option autoImplicit false

namespace SyracuseQuotient

/-- Paired integer equations with a common affine offset on each block. -/
structure Tracks (r p B : ℕ) where
  /-- Cumulative number of letters from the terminal cut. -/
  N : ℕ → ℕ
  /-- Ternary multiples of the states on the first track. -/
  X : ℕ → ℕ
  /-- Ternary multiples of the states on the second track. -/
  Y : ℕ → ℕ
  /-- First dyadic clock. -/
  u : Fin r → ℕ
  /-- Second dyadic clock. -/
  v : Fin r → ℕ
  /-- Common scaled affine offset. -/
  O : Fin r → ℕ
  /-- Excess of the smaller clock over the length. -/
  w : Fin r → ℕ
  /-- The empty segment. -/
  initial : N 0 = 0
  /-- A full period. -/
  terminal : N r = p
  /-- Successive segments are nested. -/
  ordered : Monotone N
  /-- Nonzero first state. -/
  first : 0 < X 0
  /-- Nonzero second state. -/
  second : 0 < Y 0
  /-- Small origin. -/
  low : X 0 ≤ 2 ^ B
  /-- Forward growth up to the other origin. -/
  rise : Y 0 * 2 ^ p ≤ 3 ^ p * 2 ^ B
  /-- Nonzero offsets. -/
  positive : ∀ i, 0 < O i
  /-- Recursion on the first track. -/
  left : ∀ i : Fin r, X (i.val+1) + O i = 2 ^ u i * X i.val
  /-- Recursion on the second track. -/
  right : ∀ i : Fin r, Y (i.val+1) + O i = 2 ^ v i * Y i.val
  /-- The first state carries its cumulative ternary power. -/
  ternaryX : ∀ j, j ≤ r → 3 ^ N j ∣ X j
  /-- The second state carries its cumulative ternary power. -/
  ternaryY : ∀ j, j ≤ r → 3 ^ N j ∣ Y j
  /-- The states of a proper translation are distinct. -/
  distinct : ∀ j, j ≤ r → X j ≠ Y j
  /-- First clock bound. -/
  boundU : ∀ i, u i ≤ 6 * (p+B)
  /-- Second clock bound. -/
  boundV : ∀ i, v i ≤ 6 * (p+B)
  /-- The offset costs at most its length charge and excess. -/
  offset : ∀ i : Fin r, O i ≤ 3 ^ N (i.val+1) * 2 ^ (B+w i)
  /-- Total excess bound obtained by telescoping the pair maxima. -/
  budget : 2 ^ (p + ∑ i, w i) ≤ 3 ^ p * 2 ^ (r*B)

end SyracuseQuotient

/-!
# Affine transfers on a block

The offset omits the last clock letter. Positive letters bound the
offset by the excess of the clock over the length.
-/

set_option autoImplicit false

namespace SyracuseQuotient

open SyracuseRotation

/-- The accumulated additive term when the powers of two are cleared. -/
def blockOffset (C : Cycle) (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | l+1 => 3 * blockOffset C a l + C.K * 2 ^ C.clock a l

/-- The last letter adds to the clock of the preceding rows. -/
private theorem clock_succ (C : Cycle) (a l : ℕ) :
    C.clock a (l+1) = C.clock a l + C.e (a+l) := by
  simp only [Cycle.clock, Finset.sum_range_succ]

/-- Each letter spends at least one unit of clock. -/
theorem length_le_clock (C : Cycle) (a l : ℕ) : l ≤ C.clock a l := by
  induction l with
  | zero => exact Nat.zero_le _
  | succ l ih =>
    rw [clock_succ]
    have h := C.he (a+l)
    omega

/-- A whole block has a ternary multiplier and the accumulated offset. -/
theorem block_transfer (C : Cycle) (a l : ℕ) :
    2 ^ C.clock a l * C.X (a+l) = 3 ^ l * C.X a + blockOffset C a l := by
  induction l with
  | zero => simp [Cycle.clock, blockOffset]
  | succ l ih =>
    rw [clock_succ, pow_add, mul_assoc, show a+(l+1) = a+l+1 by omega, C.row]
    calc
      _ = 3 * (2 ^ C.clock a l * C.X (a+l)) + C.K * 2 ^ C.clock a l := by ring
      _ = _ := by rw [ih, blockOffset, pow_succ]; ring

/-- The offsets agree when all letters before the last agree. -/
theorem blockOffset_eq (C : Cycle) (a t l : ℕ)
    (h : ∀ j, j+1 < l → C.e (a+j) = C.e (a+j+t)) :
    blockOffset C a l = blockOffset C (a+t) l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have hclock : C.clock a l = C.clock (a+t) l := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [Nat.add_right_comm a t j]
      exact h j (by omega)
    rw [blockOffset, blockOffset, ih (fun j hj => h j (by omega)), hclock]

/-- A positive block has a positive offset. -/
theorem blockOffset_pos (C : Cycle) (a l : ℕ) (hl : 0 < l) :
    0 < blockOffset C a l := by
  cases l with
  | zero => omega
  | succ l =>
    rw [blockOffset]
    have h := C.hK
    positivity

/-- The excess clock bounds the additive offset and the terminal power. -/
private theorem blockOffset_add_pow_le (C : Cycle) (a l : ℕ) :
    blockOffset C a l + C.K * 2 ^ C.clock a l ≤
      3 ^ l * C.K * 2 ^ (C.clock a l-l) := by
  induction l with
  | zero => simp [blockOffset, Cycle.clock]
  | succ l ih =>
    let u := C.clock a l
    let v := C.e (a+l)-1
    have hv : C.e (a+l) = v+1 := by dsimp [v]; have h := C.he (a+l); omega
    have hu : l ≤ u := length_le_clock C a l
    have hpow : (2 : ℕ) ^ (u+(v+1)) = 2^u * (2*2^v) := by
      rw [pow_add, pow_succ]
      ring
    have hp : 0 < (2 : ℕ)^v := by positivity
    have hM : 3 * blockOffset C a l ≤ (3 * blockOffset C a l) * 2^v :=
      Nat.le_mul_of_pos_right _ hp
    have hK : C.K*2^u ≤ (C.K*2^u)*2^v := Nat.le_mul_of_pos_right _ hp
    rw [blockOffset, clock_succ, hv]
    change 3 * blockOffset C a l + C.K * 2^u + C.K * 2^(u+(v+1)) ≤
      3^(l+1) * C.K * 2^(u+(v+1)-(l+1))
    rw [hpow, show u+(v+1)-(l+1) = u-l+v by omega]
    calc
      _ ≤ (3 * blockOffset C a l) * 2^v + (C.K*2^u)*2^v + C.K*(2^u*(2*2^v)) :=
        Nat.add_le_add_right (Nat.add_le_add hM hK) _
      _ = (3*2^v) * (blockOffset C a l + C.K*2^u) := by ring
      _ ≤ (3*2^v) * (3^l*C.K*2^(u-l)) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ, pow_add]; ring

/-- The block offset is paid by its ternary multiplier and excess clock. -/
theorem blockOffset_le (C : Cycle) (a l : ℕ) :
    blockOffset C a l ≤ 3 ^ l * C.K * 2 ^ (C.clock a l-l) :=
  (Nat.le_add_right _ _).trans (blockOffset_add_pow_le C a l)

/-- A common offset forces a dyadic divisor of the distinct input difference. -/
theorem pair_max_bound (l u v x y x' y' M : ℕ) (hn : x ≠ y)
    (hx : 2^u*x' = 3^l*x+M) (hy : 2^v*y' = 3^l*y+M) :
    2 ^ min u v ≤ max x y := by
  let d := (2 : ℕ)^min u v
  have hd₁ : d ∣ 3^l*x+M := by
    rw [← hx]
    exact (pow_dvd_pow 2 (min_le_left u v)).trans (dvd_mul_right _ _)
  have hd₂ : d ∣ 3^l*y+M := by
    rw [← hy]
    exact (pow_dvd_pow 2 (min_le_right u v)).trans (dvd_mul_right _ _)
  have hcop : Nat.Coprime d (3^l) :=
    ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  have hdiv : d ∣ max x y - min x y := by
    apply hcop.dvd_of_dvd_mul_left
    rcases le_total x y with h | h
    · rw [max_eq_right h, min_eq_left h, Nat.mul_sub_left_distrib, ← Nat.add_sub_add_right]
      exact Nat.dvd_sub hd₂ hd₁
    · rw [max_eq_left h, min_eq_right h, Nat.mul_sub_left_distrib, ← Nat.add_sub_add_right]
      exact Nat.dvd_sub hd₁ hd₂
  have hpos : 0 < max x y - min x y := by omega
  exact (Nat.le_of_dvd hpos hdiv).trans (Nat.sub_le _ _)

end SyracuseQuotient

/-!
# Extracting a stream from finite runs

Persistent labels are chosen at each position. A finite prefix can be
discarded so that every remaining label has two original occurrences,
which bound its clock and offset.
-/

set_option autoImplicit false

namespace SyracuseVocab

open Filter SyracuseRotation SyracuseQuotient

/-- Two distinct positions in the original label sequence carry the label. -/
private def Repeated {d : ℕ} (w : ℕ → Fin d) (a : Fin d) : Prop :=
  ∃ i j : ℕ, i ≠ j ∧ w i = a ∧ w j = a

/-- Past a finite cut, each label has two occurrences somewhere in the sequence. -/
private theorem repeated_after_cut {d : ℕ} (w : ℕ → Fin d) :
    ∃ s : ℕ, ∀ i, Repeated w (w (s+i)) := by
  classical
  have hcut (a : Fin d) : ∃ c : ℕ, ∀ i, c ≤ i → w i = a → Repeated w a := by
    by_cases he : ∃ j, w j = a
    · obtain ⟨j, hj⟩ := he
      exact ⟨j+1, fun i hi hs => ⟨j, i, by omega, hj, hs⟩⟩
    · exact ⟨0, fun i _ hs => False.elim (he ⟨i, hs⟩)⟩
  choose c hc using hcut
  let s := Finset.univ.sup c
  have hle (a : Fin d) : c a ≤ s := Finset.le_sup (f := c) (Finset.mem_univ a)
  exact ⟨s, fun i => hc (w (s+i)) (s+i) ((hle _).trans (Nat.le_add_right _ _)) rfl⟩

/-- Two sampled occurrences of one map bound its clock and offset. -/
private theorem repeated_bounds {d h N g : ℕ} (R : Run d h N g)
    (a : Fin d) (i j : ℕ) (hi : i < N) (hj : j < N) (hij : i ≠ j)
    (hwi : R.w i = a) (hwj : R.w j = a) :
    R.u a ≤ (2*(h+max i j)+1)*g ∧ R.M a ≤ 2^((2*(h+max i j)+1)*g) := by
  let H := h+max i j
  have hi' : i+1 ≤ N := hi
  have hxi : R.x i ≤ 2^(H*g) :=
    (R.bound i hi.le).trans
      (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_right _ (Nat.add_le_add_left (le_max_left i j) h)))
  have hxj : R.x j ≤ 2^(H*g) :=
    (R.bound j hj.le).trans
      (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_right _ (Nat.add_le_add_left (le_max_right i j) h)))
  have hleft : 2^R.u a * R.x (i+1) = 3^g * R.x i + R.M a := by
    simpa only [hwi] using R.step i hi
  have hright : 2^R.u a * R.x (j+1) = 3^g * R.x j + R.M a := by
    simpa only [hwj] using R.step j hj
  have hpow : 2^R.u a ≤ max (R.x i) (R.x j) := by
    simpa only [min_self] using
      pair_max_bound g (R.u a) (R.u a) (R.x i) (R.x j) _ _ (R.M a)
        (R.distinct i j hi.le hj.le hij) hleft hright
  have hu : R.u a ≤ H*g :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (hpow.trans (max_le hxi hxj))
  have hicut : h+(i+1) ≤ H+1 := by
    have he : i ≤ max i j := le_max_left _ _
    dsimp [H]
    omega
  change R.u a ≤ (2*H+1)*g ∧ R.M a ≤ 2^((2*H+1)*g)
  refine ⟨hu.trans (Nat.mul_le_mul_right _ (by omega)), ?_⟩
  calc
    R.M a ≤ 3^g*R.x i+R.M a := Nat.le_add_left _ _
    _ = 2^R.u a * R.x (i+1) := hleft.symm
    _ ≤ 2^(H*g)*2^((H+1)*g) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hu)
        ((R.bound (i+1) hi').trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hicut)))
    _ = _ := by rw [← pow_add, ← Nat.add_mul]; congr 2; omega

/-- Growing finite runs with distinct states produce a bounded stream on the comparison filter. -/
theorem stream_of_runs {d h : ℕ}
    (hbad : ∀ n : ℕ, ∃ g : ℕ, n+1 ≤ g ∧ Nonempty (Run d h (n+1) g)) :
    Nonempty (Stream d) := by
  classical
  choose g hg hr using hbad
  let R (n : ℕ) : Run d h (n+1) (g n) := Classical.choice (hr n)
  have hlabels (i : ℕ) : ∃ a : Fin d, ∀ᶠ n in along, (R n).w i = a :=
    stable_choice _ (Filter.Eventually.of_forall fun n => ⟨(R n).w i, rfl⟩)
  choose w hw using hlabels
  obtain ⟨s, hs⟩ := repeated_after_cut w
  have hlocal (a : Fin d) : ∃ c : ℕ, Repeated w a →
      ∀ᶠ n in along, (R n).u a ≤ c*g n ∧ (R n).M a ≤ 2^(c*g n) := by
    by_cases ha : Repeated w a
    · obtain ⟨i, j, hij, hwi, hwj⟩ := ha
      refine ⟨2*(h+max i j)+1, fun _ => ?_⟩
      filter_upwards [hw i, hw j, along_le (eventually_ge_atTop (max i j))]
        with n hi hj hn
      exact repeated_bounds (R n) a i j (by omega) (by omega) hij
        (hi.trans hwi) (hj.trans hwj)
    · exact ⟨0, fun h' => False.elim (ha h')⟩
  choose c hc using hlocal
  let C := Finset.univ.sup c
  let u (a : Fin d) (n : ℕ) := min ((R n).u a) (C*g n)
  let M (a : Fin d) (n : ℕ) := min ((R n).M a) (2^(C*g n))
  let x (i n : ℕ) := if s+i ≤ n+1 then (R n).x (s+i) else 1
  have hclip (a : Fin d) (ha : Repeated w a) :
      ∀ᶠ n in along, u a n = (R n).u a ∧ M a n = (R n).M a := by
    have hca : c a ≤ C := Finset.le_sup (f := c) (Finset.mem_univ a)
    filter_upwards [hc a ha] with n hn
    have hc' : c a*g n ≤ C*g n := Nat.mul_le_mul_right _ hca
    exact ⟨min_eq_left (hn.1.trans hc'),
      min_eq_left (hn.2.trans (Nat.pow_le_pow_right (by decide) hc'))⟩
  refine ⟨{
    g := g
    hg := hg
    C := C
    h := h+s
    x := x
    w := fun i => w (s+i)
    u := u
    M := M
    pos := ?_
    hx := ?_
    bound := ?_
    hu := fun _ _ => min_le_right _ _
    hM := fun _ _ => min_le_right _ _
    inj := ?_
    step := ?_
  }⟩
  · intro a n
    exact lt_min ((R n).pos a) (by positivity)
  · intro i n
    dsimp only [x]
    split
    · exact (R n).hx _ (by assumption)
    · decide
  · intro i n
    dsimp only [x]
    split
    · rename_i hi
      simpa only [Nat.add_assoc] using (R n).bound (s+i) hi
    · exact Nat.succ_le_of_lt (by positivity)
  · intro i j he
    by_contra hn
    have hh : ∀ᶠ n in along, (x i n : ℚ) = x j n := Germ.coe_eq.mp he
    obtain ⟨n, heq, hlarge⟩ :=
      (hh.and (along_le (eventually_ge_atTop (s+max i j)))).exists
    have hi : s+i ≤ n+1 := by omega
    have hj : s+j ≤ n+1 := by omega
    have heq' : x i n = x j n := by exact_mod_cast heq
    simp only [x, if_pos hi, if_pos hj] at heq'
    exact (R n).distinct (s+i) (s+j) hi hj (by omega) heq'
  · intro i
    filter_upwards [hw (s+i), hclip (w (s+i)) (hs i),
      along_le (eventually_ge_atTop (s+i+1))] with n hlabel hob hn
    have hi : s+i < n+1 := by omega
    have hj : s+(i+1) ≤ n+1 := by omega
    have hstep := (R n).step (s+i) hi
    rw [hlabel] at hstep
    simpa only [x, if_pos hi.le, if_pos hj, hob.1, hob.2, Nat.add_assoc] using hstep

end SyracuseVocab

/-!
# A bounded collection of affine maps forces a state to repeat

Comparison of the two bases eliminates the cost of every dyadic
translate and all previously accumulated ternary powers. The remaining
gain per stage and track eventually exceeds the height cost.
-/

set_option autoImplicit false

namespace SyracuseVocab

open Filter SyracuseRotation SyracuseQuotient Module Submodule

noncomputable section

/-- Remove the common dyadic and ternary factors from the comparison. -/
private theorem cancel_factors {a s l t Z C U q P : ℕ} (ha : 0 < a) (ht : s+l ≤ t)
    (hr : Z ≤ a * (3^s * C)) (hc : (a * 3^t)^P ≤ Z^P * U * q) :
    (3^l)^P ≤ C^P * U * q := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (a * 3^s)^P by positivity)
  calc
    (a * 3^s)^P * (3^l)^P = (a * 3^(s+l))^P := by rw [← mul_pow, mul_assoc, pow_add]
    _ ≤ (a * 3^t)^P := Nat.pow_le_pow_left
      (Nat.mul_le_mul_left a (Nat.pow_le_pow_right (by decide) ht)) P
    _ ≤ (a * (3^s * C))^P * U * q := hc.trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr P)))
    _ = (a * 3^s)^P * (C^P * U * q) := by simp only [mul_pow, mul_assoc]

/-- A stream of distinct integral states is inconsistent with the integer comparison. -/
theorem Stream.impossible {d : ℕ} (S : Stream d) (hc : SyracuseAmp.integer_cover) : False := by
  classical
  obtain ⟨b, hb⟩ := S.tail_independent hc
  apply window_absurd d (S.h+b) S.C S.g S.hg
  intro m T _ _
  obtain ⟨k,hk⟩ := dimBox_growth S.u T
  obtain ⟨U,hU⟩ := S.left_bound (m := m) (T := T) (k := k) b
  obtain ⟨B,A,hB,hA,hs,hcard,hw⟩ := shifted_bases (T := T)
    (D := m * dimBox S.u k) (stage (d := d) (m := m) (T := T) (k := k))
    (S.realVec b) (S.primeVec b) (fun j => Nat.le_of_lt_succ j.1.isLt)
    (S.prefix_span b) (fun i _ hi => S.layer_rank b hb i hi)
  refine ⟨dimBox S.u k,dimBox S.u (k+T),U,dimBox_pos S.u k,hk,?_⟩
  intro P hP
  let z (j : A) (n : ℕ) := (S.right b j.val n : ℤ)
  have hz (j : A) : intSeq (z j) = S.primeVec b j.val := S.prime_eq b j.val
  have hZ : LinearIndependent ℚ (fun j : A => intSeq (z j)) := by
    simp_rw [hz]
    exact hA
  have hsp (j : A) : intSeq (z j) ∈
      span ℚ (Set.range fun l : B => S.realVec b l.val) := by
    rw [hz]
    exact hs j.val
  obtain ⟨q,hq,hcmp⟩ := compare_bases hc (fun j : B => S.left b j.val) z
    (fun j : B => S.shift j.val) (fun j : A => fun n => stage j.val * S.g n)
    (fun j => S.left_pos b j.val) (fun j => S.left_dvd b j.val)
    (fun j => S.right_dvd b j.val) hB hZ hsp hcard P hP
  refine ⟨q,hq,?_⟩
  filter_upwards [hcmp] with n hn
  have h := hn (2^(U*S.g n)) (by positivity) (fun j => hU j.val n)
  rw [Finset.prod_pow_eq_pow_sum (a := (3 : ℕ))] at h
  exact cancel_factors (Finset.prod_pos fun _ _ => by positivity)
    (hw (S.g n)) (S.real_cost b B hB n) h

/-- The number of distinct steps is uniformly bounded for long blocks. -/
theorem no_runs (hc : SyracuseAmp.integer_cover) :
    ∀ d h : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ g : ℕ, N ≤ g → IsEmpty (Run d h N g) := by
  intro d h
  by_contra! hn
  obtain ⟨S⟩ := stream_of_runs (d := d) (h := h) (fun n => hn (n+1) (by omega))
  exact S.impossible hc

end

end SyracuseVocab

/-!
# Algebraic integer matrices at two finite places

Integral divisibility of each row is enough to estimate the
three-place product. The estimate permits vanishing row values.
The real forms are the coordinate projections throughout.
-/

set_option autoImplicit false

namespace SyracuseAmp

/-- The finite places in the height estimate. -/
private def primes : Finset ℕ := {2, 3}

/-- Primality of the two places. -/
private theorem primes_prime (p : ℕ) (hp : p ∈ primes) : p.Prime := by
  simp only [primes, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> decide

/-- Split the dependent product into the two finite places. -/
private theorem split_primes (f : {p : ℕ // p ∈ primes} → ℝ) :
    (∏ p, f p) = f ⟨2, by simp [primes]⟩ * f ⟨3, by simp [primes]⟩ := by
  have h : (Finset.univ : Finset {p : ℕ // p ∈ primes}) =
      {⟨2, by simp [primes]⟩, ⟨3, by simp [primes]⟩} := by
    ext p
    obtain ⟨p, hp⟩ := p
    simp only [primes, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp
  rw [h, Finset.prod_pair]
  decide

variable {n : ℕ}

/-- The two integral matrices viewed over the respective completions. -/
private noncomputable def atPrime (L M : Matrix (Fin n) (Fin n) ℤ)
    (p : ℕ) [Fact p.Prime] : Matrix (Fin n) (Fin n) ℚ_[p] :=
  (if p = 2 then L else M).map fun x => (x : ℚ_[p])

/-- Algebraicity of the real coordinate forms. -/
private theorem coord_alg (i j : Fin n) :
    IsAlgebraic ℚ ((1 : Matrix (Fin n) (Fin n) ℝ) i j) := by
  rw [Matrix.one_apply]
  split <;> first | exact isAlgebraic_one | exact isAlgebraic_zero

/-- Rational integers in each completion are algebraic. -/
private theorem atPrime_alg (L M : Matrix (Fin n) (Fin n) ℤ)
    (p : ℕ) [Fact p.Prime] (_ : p ∈ primes) (i j : Fin n) :
    IsAlgebraic ℚ (atPrime L M p i j) := by
  let z : ℤ := (if p = 2 then L else M) i j
  change IsAlgebraic ℚ (z : ℚ_[p])
  simpa only [map_intCast] using (isAlgebraic_algebraMap (A := ℚ_[p]) (z : ℚ))

/-- The determinant test survives the change of scalars. -/
private theorem atPrime_det (L M : Matrix (Fin n) (Fin n) ℤ)
    (hL : L.det ≠ 0) (hM : M.det ≠ 0) (p : ℕ) [Fact p.Prime] (_ : p ∈ primes) :
    (atPrime L M p).det ≠ 0 := by
  rw [atPrime, ← Int.cast_det, Int.cast_ne_zero]
  split <;> assumption

/-- A signed multiple of a prime power has the corresponding norm bound. -/
private theorem norm_signed (p : ℕ) [Fact p.Prime] (a : ℕ) (z : ℤ)
    (h : (p : ℤ)^a ∣ z) : ‖(z : ℚ_[p])‖ ≤ ((p : ℝ)^a)⁻¹ := by
  obtain ⟨w, rfl⟩ := h
  rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Padic.padicNormE.mul,
    Padic.norm_p_pow, zpow_neg, zpow_natCast]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (Padic.norm_int_le_one (p := p) w)
    (by positivity : 0 ≤ ((p : ℝ)^a)⁻¹)

/-- Product bound at one prime for the specified divisors of all rows. -/
private theorem prime_bound (p : ℕ) [Fact p.Prime] (L : Matrix (Fin n) (Fin n) ℤ)
    (x : Fin n → ℤ) (a : Fin n → ℕ)
    (ha : ∀ i, (p : ℤ)^(a i) ∣ L.mulVec x i) :
    (∏ i, ‖(L.map fun z => (z : ℚ_[p])).mulVec (fun j => (x j : ℚ_[p])) i‖) ≤
      (∏ i, (p : ℝ)^(a i))⁻¹ := by
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => ?_)
  simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul] using
    norm_signed p (a i) _ (ha i)

/-- Transfer a strict inequality between integer powers to the height exponent. -/
private theorem small_ratio (r P D U : ℕ) (hr : 0 < r) (hd : 0 < D) (hu : 0 < U)
    (h : P^r * U < D^r) : (P : ℝ) / D < (U : ℝ)^(-(1/(r : ℝ))) := by
  have hU : (0 : ℝ) < U := by exact_mod_cast hu
  have hR : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have h' : (P : ℝ)^r * U < (D : ℝ)^r := by exact_mod_cast h
  by_contra! hge
  have hmono := pow_le_pow_left₀ (Real.rpow_nonneg hU.le _) hge r
  rw [← Real.rpow_mul_natCast hU.le, neg_mul, div_mul_cancel₀ _ hR,
    Real.rpow_neg_one, div_pow] at hmono
  have hpow : 0 < (D : ℝ)^r := by positivity
  have hh := (le_div_iff₀ hpow).mp hmono
  rw [← div_eq_inv_mul, div_le_iff₀ hU] at hh
  exact h'.not_ge hh

/-- The analytic input bounds all positive integral vectors of a fixed dimension. -/
theorem integral_spaces (hs : SyracuseSparse.subspace) (hn : 2 ≤ n)
    (L M : Matrix (Fin n) (Fin n) ℤ) (hL : L.det ≠ 0) (hM : M.det ≠ 0)
    (r : ℕ) (hr : 0 < r) :
    ∃ T : Finset (Submodule ℚ (Fin n → ℚ)), (∀ V ∈ T, V ≠ ⊤) ∧
      ∀ (x a b : Fin n → ℕ) (U : ℕ),
        (∀ i, 0 < x i) → (∀ i, x i ≤ U) →
        (∀ i, (2 : ℤ)^(a i) ∣ L.mulVec (fun j => (x j : ℤ)) i) →
        (∀ i, (3 : ℤ)^(b i) ∣ M.mulVec (fun j => (x j : ℤ)) i) →
        (∏ i, x i)^r * U < (∏ i, 2^(a i) * 3^(b i))^r →
          ∃ V ∈ T, (fun i => (x i : ℚ)) ∈ V := by
  obtain ⟨T, hT, hc⟩ :=
    hs n hn primes primes_prime 1 coord_alg (by simp)
      (atPrime L M) (atPrime_alg L M) (atPrime_det L M hL hM)
      (1 / (r : ℝ)) (by positivity)
  refine ⟨T, hT, ?_⟩
  intro x a b U hx hU ha hb h
  let i₀ : Fin n := ⟨0, by omega⟩
  let z : Fin n → ℤ := fun j => (x j : ℤ)
  have hz : z ≠ 0 := by
    intro he
    have h0 := congrFun he i₀
    simp [z, (hx i₀).ne'] at h0
  let N := Finset.univ.sup x
  have hn₀ : 0 < N := (hx i₀).trans_le (Finset.le_sup (f := x) (Finset.mem_univ i₀))
  have hnU : N ≤ U := Finset.sup_le fun i _ => hU i
  have hsml := small_ratio r (∏ i, x i) (∏ i, 2^(a i)*3^(b i)) N hr
    (Finset.prod_pos fun _ _ => by positivity) hn₀
    ((Nat.mul_le_mul_left _ hnU).trans_lt h)
  let fp (p : {p : ℕ // p ∈ primes}) : ℝ :=
    haveI : Fact p.1.Prime := ⟨primes_prime p.1 p.2⟩
    ∏ i : Fin n, ‖(atPrime L M p.1).mulVec (fun j => (z j : ℚ_[p.1])) i‖
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h2 : fp ⟨2, by simp [primes]⟩ ≤ (∏ i, (2 : ℝ)^(a i))⁻¹ := by
    simpa only [fp, atPrime, if_true, Nat.cast_ofNat] using prime_bound 2 L z a ha
  have h3 : fp ⟨3, by simp [primes]⟩ ≤ (∏ i, (3 : ℝ)^(b i))⁻¹ := by
    simpa only [fp, atPrime, show (3 : ℕ) ≠ 2 by decide, if_false, Nat.cast_ofNat] using
      prime_bound 3 M z b hb
  have hfp : (∏ p, fp p) ≤ ((∏ i, 2^(a i) * 3^(b i) : ℕ) : ℝ)⁻¹ := by
    rw [split_primes, Nat.cast_prod]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Finset.prod_mul_distrib,
      mul_inv]
    have hnn : 0 ≤ fp ⟨3, by simp [primes]⟩ := Finset.prod_nonneg fun _ _ => norm_nonneg _
    exact mul_le_mul h2 h3 hnn (by positivity)
  have hreal : (∏ i : Fin n, |(1 : Matrix (Fin n) (Fin n) ℝ).mulVec
      (fun j => (z j : ℝ)) i|) = ((∏ i, x i : ℕ) : ℝ) := by
    simp [z, abs_of_nonneg]
  have hheight : Finset.univ.sup (fun i => (z i).natAbs) = N := by simp [z, N]
  obtain ⟨V, hv, hmem⟩ := hc z hz (by
    rw [hheight, hreal]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hfp (Nat.cast_nonneg _))
    rwa [← div_eq_mul_inv])
  exact ⟨V, hv, by simpa only [z, Int.cast_natCast] using hmem⟩

end SyracuseAmp

/-!
# Integral equations for proper rational subspaces

The annihilator of a proper subspace can be written with one
denominator for all coordinates. This gives a finite family of
nonzero integer relations from a finite cover.
-/

set_option autoImplicit false

namespace SyracuseAmp

variable {ι : Type} [Fintype ι]

/-- A finite list of rational numbers admits a common positive denominator. -/
theorem clear_vector (v : ι → ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∃ c : ι → ℤ, ∀ i, (c i : ℚ) = d * v i := by
  let A : Matrix Unit ι ℚ := Matrix.of fun _ i => v i
  refine ⟨A.den, Nat.pos_of_ne_zero A.den_ne_zero, fun i => A.num () i, ?_⟩
  intro i
  rw [mul_comm]
  exact (div_eq_iff (Nat.cast_ne_zero.mpr A.den_ne_zero)).mp (A.num_div_den () i)

/-- Duality on the quotient gives an annihilator nonzero on the full space. -/
private theorem annihilator (V : Submodule ℚ (ι → ℚ)) (hv : V ≠ ⊤) :
    ∃ f : (ι → ℚ) →ₗ[ℚ] ℚ, f ≠ 0 ∧ ∀ x ∈ V, f x = 0 := by
  obtain ⟨x, hx⟩ : ∃ x : ι → ℚ, x ∉ V := by
    by_contra! hall
    apply hv
    ext x
    simp [hall]
  have hq : V.mkQ x ≠ 0 := by
    intro h
    exact hx ((Submodule.Quotient.mk_eq_zero V).mp h)
  obtain ⟨g, hg⟩ : ∃ g : ((ι → ℚ) ⧸ V) →ₗ[ℚ] ℚ, g (V.mkQ x) = 1 :=
    Module.Projective.exists_dual_eq_one ℚ hq
  refine ⟨g.comp V.mkQ, ?_, ?_⟩
  · intro hf
    have h := congrArg (fun l : (ι → ℚ) →ₗ[ℚ] ℚ => l x) hf
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, hg] at h
    norm_num at h
  · intro y hy
    have hyq : V.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero V).mpr hy
    simp only [LinearMap.comp_apply, hyq, map_zero]

/-- Evaluate a linear functional using its values at the coordinate vectors. -/
private theorem expand_linear [DecidableEq ι] (f : (ι → ℚ) →ₗ[ℚ] ℚ) (x : ι → ℚ) :
    (∑ i, f (Pi.single i 1) * x i) = f x := by
  have he : (∑ i, x i • (Pi.single i 1 : ι → ℚ)) = x := by
    ext j
    rw [Finset.sum_apply, Fintype.sum_eq_single j]
    · simp
    · intro i hi
      simp [Pi.single_eq_of_ne hi.symm]
  conv => rhs; rw [← he, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]

/-- One nonzero integral relation vanishes throughout the subspace. -/
private theorem one_equation (V : Submodule ℚ (ι → ℚ)) (hv : V ≠ ⊤) :
    ∃ c : ι → ℤ, c ≠ 0 ∧
      ∀ x : ι → ℕ, (fun i => (x i : ℚ)) ∈ V → (∑ i, c i * (x i : ℤ)) = 0 := by
  classical
  obtain ⟨f, hf, hann⟩ := annihilator V hv
  obtain ⟨d, hd, c, hc⟩ := clear_vector (fun i => f (Pi.single i 1))
  have he (z : ι → ℚ) : (∑ i, (c i : ℚ) * z i) = d * f z := by
    rw [← expand_linear f z, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hc, mul_assoc]
  refine ⟨c, ?_, ?_⟩
  · intro hzero
    apply hf
    apply LinearMap.ext
    intro z
    have h := he z
    rw [hzero] at h
    simpa [hd.ne', eq_comm] using h
  · intro x hx
    have h := he (fun i => (x i : ℚ))
    rw [hann _ hx, mul_zero] at h
    exact_mod_cast h

/-- Replace an entire finite cover by a finite set of integer equations. -/
theorem finite_equations (T : Finset (Submodule ℚ (ι → ℚ))) (hT : ∀ V ∈ T, V ≠ ⊤) :
    ∃ S : Finset (ι → ℤ), (∀ c ∈ S, c ≠ 0) ∧
      ∀ x : ι → ℕ, (∃ V ∈ T, (fun i => (x i : ℚ)) ∈ V) →
        ∃ c ∈ S, (∑ i, c i * (x i : ℤ)) = 0 := by
  classical
  choose c hc hf using fun V : ↥T => one_equation V.val (hT _ V.property)
  refine ⟨T.attach.image c, ?_, ?_⟩
  · intro v hv
    obtain ⟨V, _, rfl⟩ := Finset.mem_image.mp hv
    exact hc V
  · rintro x ⟨V, hv, hx⟩
    exact ⟨c ⟨V, hv⟩, Finset.mem_image_of_mem c (T.mem_attach _), hf ⟨V, hv⟩ x hx⟩

end SyracuseAmp

/-!
# The finite integral cover

Use a simultaneous reindexing of the matrix rows and columns so
the arithmetic estimate can be applied on any finite index type.
-/

set_option autoImplicit false

namespace SyracuseAmp

variable {ι : Type} [Fintype ι]

/-- Simultaneous reindexing preserves the divisibility at the corresponding row. -/
private theorem reindex_dvd {n : ℕ} (e : ι ≃ Fin n) (L : Matrix ι ι ℤ)
    (x a : ι → ℕ) (p : ℤ) (h : ∀ i, p^(a i) ∣ L.mulVec (fun j => (x j : ℤ)) i)
    (i : Fin n) : p^(a (e.symm i)) ∣
      (Matrix.reindex e e L).mulVec (fun j => (x (e.symm j) : ℤ)) i := by
  rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
  simpa only [Function.comp_def, Equiv.symm_symm, Equiv.symm_apply_apply] using h (e.symm i)

/-- Two nonsingular integer forms and a strict deficit give finitely many integer equations. -/
theorem integer_of_subspace (hs : SyracuseSparse.subspace) : integer_cover := by
  intro ι hfin heq hn L M hL hM r hr
  let n := Fintype.card ι
  let e : ι ≃ Fin n := Fintype.equivFin ι
  obtain ⟨T, hT, hc⟩ := integral_spaces hs hn (Matrix.reindex e e L) (Matrix.reindex e e M)
    (by rwa [Matrix.det_reindex_self]) (by rwa [Matrix.det_reindex_self]) r hr
  obtain ⟨S, hS, hrel⟩ := finite_equations T hT
  let pull (c : Fin n → ℤ) (i : ι) := c (e i)
  refine ⟨S.image pull, ?_, ?_⟩
  · intro u hu
    obtain ⟨c, hc', rfl⟩ := Finset.mem_image.mp hu
    intro h
    apply hS _ hc'
    ext i
    simpa [pull] using congrFun h (e.symm i)
  intro x a b U hx hU ha hb h
  have hdef : (∏ i : Fin n, x (e.symm i))^r * U <
      (∏ i : Fin n, 2^(a (e.symm i)) * 3^(b (e.symm i)))^r := by
    rw [e.symm.prod_comp x, e.symm.prod_comp (fun j => 2^(a j)*3^(b j))]
    exact h
  obtain ⟨c, hmem, he⟩ := hrel (fun i => x (e.symm i))
    (hc _ (fun i => a (e.symm i)) (fun i => b (e.symm i)) U
      (fun i => hx _) (fun i => hU _) (reindex_dvd e L x a 2 ha)
      (reindex_dvd e M x b 3 hb) hdef)
  refine ⟨pull c, Finset.mem_image_of_mem pull hmem, ?_⟩
  rw [← e.symm.sum_comp (fun i => pull c i * (x i : ℤ))]
  simpa only [pull, Equiv.apply_symm_apply] using he

end SyracuseAmp

/-!
# Affine diversity in an open run of distinct positive states
-/

set_option autoImplicit false

namespace SyracuseVocab

/-- No endpoint or periodicity assumptions are needed for the local obstruction. -/
theorem affine_count (hs : SyracuseSparse.subspace) :
    ∀ d h : ℕ, ∃ N : ℕ, 0 < N ∧
      ∀ g : ℕ, N ≤ g → ∀ x u M : ℕ → ℕ,
        (∀ i, i ≤ N → 0 < x i) →
        (∀ i, i ≤ N → x i ≤ 2 ^ ((h+i)*g)) →
        (∀ i, i < N → 0 < M i) →
        (∀ i, i < N → 2 ^ u i * x (i+1) = 3 ^ g * x i + M i) →
        (∀ i j, i < j → j ≤ N → x i ≠ x j) →
          d < ((Finset.range N).image fun i => (u i,M i)).card := by
  intro d h
  obtain ⟨N,hN,hempty⟩ := no_runs (SyracuseAmp.integer_of_subspace hs) d h
  refine ⟨N,hN,?_⟩
  intro g hg x u M hx hb hp hstep hd
  by_contra! hcard
  obtain ⟨w,r,hr⟩ := representatives d N hN (fun i => (u i,M i)) hcard
  let R : Run d h N g := {
    x := x
    w := w
    u := fun a => u (r a).val
    M := fun a => M (r a).val
    pos := fun a => hp _ (r a).isLt
    hx := hx
    bound := hb
    distinct := fun i j hi hj hij => by
      rcases lt_or_gt_of_ne hij with h'|h'
      · exact hd i j h' hj
      · exact (hd j i h' hi).symm
    step := fun i hi => by
      obtain ⟨hu,hm⟩ := Prod.mk.inj (hr i hi)
      rw [hu,hm]
      exact hstep i hi
  }
  exact (hempty g hg).false R

end SyracuseVocab

theorem solution :
    ∀ d h : ℕ, ∃ N : ℕ, 0 < N ∧
      ∀ g : ℕ, N ≤ g → ∀ x u M : ℕ → ℕ,
        (∀ i, i ≤ N → 0 < x i) →
        (∀ i, i ≤ N → x i ≤ 2 ^ ((h+i)*g)) →
        (∀ i, i < N → 0 < M i) →
        (∀ i, i < N → 2 ^ u i * x (i+1) = 3 ^ g * x i + M i) →
        (∀ i j, i < j → j ≤ N → x i ≠ x j) →
          d < ((Finset.range N).image fun i => (u i,M i)).card :=
  SyracuseVocab.affine_count SubspaceTheorem.p_adic_subspace_theorem
