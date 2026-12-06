-- Prove2me | solution 1 for OpenProblems.QEDE018.tileProb_tendsto_one_of_one_le
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T18:09:03.05992+00:00
-- url     : https://prove2.me/submissions/9794f677-e277-46fb-9af1-287ab347cd70

import Mathlib
import Definitions.hex_e1.hex_3e.Def_QED_E018

/-!
# Random Wang tiles at and above unit density

An east–west matching tile gives a directed edge from its south colour to its
north colour. A directed cycle tiles the plane by repeating each tile across a
row and cycling through the rows vertically. We count cycles with distinct tile
indices and distinct south colours, weighting each by the reciprocal of its length.

For two compatible cycles that share a tile, the south-colour map sends the union
of their tile indices onto the union of their colours. If these sets have equal
cardinality, a common tile determines the next tile in both cycles, so they agree
up to rotation. Otherwise the missing power of the number of colours gives a
vanishing contribution to the variance for each fixed truncation length.
-/

namespace OpenProblems.QEDE018
noncomputable section

open Filter Finset
open scoped BigOperators Topology

/-! ## Prescribed edge colours -/

/-- At every selected index the vertical edges have their specified colours,
and the horizontal edges have the same colour (which is left free). -/
def Prescribed {c n : ℕ} (U : Finset (Fin n)) (S N : Fin n → Fin c)
    (T : Fin n → Fin 4 → Fin c) : Prop :=
  ∀ i ∈ U, T i 2 = S i ∧ T i 0 = N i ∧ T i 1 = T i 3

/-- A prescribed tuple is determined bijectively by the east edges of selected
tiles and the entire tiles at unselected indices. -/
def prescribedEquiv {c n : ℕ} (U : Finset (Fin n)) (S N : Fin n → Fin c) :
    {T : Fin n → Fin 4 → Fin c // Prescribed U S N T} ≃
      ((U → Fin c) × ({i : Fin n // i ∉ U} → Fin 4 → Fin c)) where
  toFun T := (fun i => T.val i 1, fun i => T.val i)
  invFun x :=
    ⟨fun i e => if hi : i ∈ U then
        if e = 0 then N i else if e = 2 then S i else x.1 ⟨i, hi⟩
      else x.2 ⟨i, hi⟩ e, by
      intro i hi
      simp [hi]⟩
  left_inv T := by
    apply Subtype.ext
    funext i e
    by_cases hi : i ∈ U
    · obtain ⟨hs, hn, hw⟩ := T.property i hi
      fin_cases e
      · simp [hi, hn]
      · simp [hi]
      · simp [hi, hs]
      · simp [hi, hw]
    · simp [hi]
  right_inv x := by
    apply Prod.ext
    · funext i
      have hi := i.property
      simp [hi]
    · funext i e
      have hi := i.property
      simp [hi]

/-- Exact count of prescribed tuples, with three independent constraints per selected tile. -/
theorem prescribed_card {c n : ℕ} (U : Finset (Fin n)) (S N : Fin n → Fin c) :
    Nat.card {T : Fin n → Fin 4 → Fin c // Prescribed U S N T}
      = c ^ (4 * n - 3 * U.card) := by
  classical
  have hU : U.card ≤ n := by
    simpa using Finset.card_le_card (Finset.subset_univ U)
  rw [Nat.card_congr (prescribedEquiv U S N), Nat.card_eq_fintype_card]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe,
    Fintype.card_subtype_compl, Fintype.card_fin]
  rw [← pow_mul, ← pow_add]
  congr 1
  omega

/-- The uniform probability of a prescribed event. -/
theorem prescribed_prob {c n : ℕ} (hc : 0 < c)
    (U : Finset (Fin n)) (S N : Fin n → Fin c) :
    (Nat.card {T : Fin n → Fin 4 → Fin c // Prescribed U S N T} : ℝ) /
      (c : ℝ) ^ (4 * n) = ((c : ℝ) ^ 3)⁻¹ ^ U.card := by
  have hU : U.card ≤ n := by
    simpa using Finset.card_le_card (Finset.subset_univ U)
  have hle : 3 * U.card ≤ 4 * n := by omega
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hc)
  rw [prescribed_card, Nat.cast_pow, inv_pow, ← pow_mul, pow_sub₀ _ hc' hle]
  apply mul_div_cancel_left₀ _ (pow_ne_zero _ hc')

/-- Compatible prescriptions can be merged, taking the first colour assignment
on its support and the second elsewhere. -/
theorem prescribed_union_compatible {c n : ℕ}
    (U V : Finset (Fin n)) (S N S' N' : Fin n → Fin c)
    (h : ∀ i ∈ U, i ∈ V → S i = S' i ∧ N i = N' i)
    (T : Fin n → Fin 4 → Fin c) :
    Prescribed U S N T ∧ Prescribed V S' N' T ↔
      Prescribed (U ∪ V) (fun i => if i ∈ U then S i else S' i)
        (fun i => if i ∈ U then N i else N' i) T := by
  constructor
  · rintro ⟨hU, hV⟩ i hi
    by_cases hmem : i ∈ U
    · simpa only [if_pos hmem] using hU i hmem
    · have hv : i ∈ V := (Finset.mem_union.mp hi).resolve_left hmem
      simpa only [if_neg hmem] using hV i hv
  · intro hu
    constructor
    · intro i hi
      simpa only [if_pos hi] using hu i (Finset.mem_union_left _ hi)
    · intro i hi
      have hv := hu i (Finset.mem_union_right _ hi)
      by_cases hmem : i ∈ U
      · obtain ⟨hs, hn⟩ := h i hmem hi
        simpa only [if_pos hmem, hs, hn] using hv
      · simpa only [if_neg hmem] using hv

/-- A cyclic sequence whose horizontal self-matches and vertical successor
matches hold gives a valid plane tiling. The row index is read modulo the
(nonzero) sequence length. -/
theorem tiles_of_cycle {c n q : ℕ} (T : Fin n → Fin 4 → Fin c)
    (σ : Fin (q + 1) → Fin n)
    (h : ∀ j, T (σ j) 1 = T (σ j) 3 ∧
      T (σ j) 0 = T (σ (j + 1)) 2) : Tiles T := by
  let idx (y : ℤ) : Fin (q + 1) := (y : ZMod (q + 1))
  have hidx (y : ℤ) : idx (y + 1) = idx y + 1 := by
    change ((↑(y + 1) : ZMod (q + 1))) = (↑y : ZMod (q + 1)) + 1
    simp only [Int.cast_add, Int.cast_one]
  refine ⟨fun p => σ (idx p.2), ?_⟩
  intro x y
  change T (σ (idx y)) 1 = T (σ (idx y)) 3 ∧
    T (σ (idx y)) 0 = T (σ (idx (y + 1))) 2
  rw [hidx]
  exact h (idx y)

/-! ## Variance on a finite sample space -/

/-- Uniform mass of a predicate on a finite sample space. -/
def uniformMass {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : ℝ :=
  (Nat.card {x // P x} : ℝ) / Fintype.card Ω

theorem uniformMass_eq_sum {Ω : Type*} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] :
    uniformMass P = (∑ x, if P x then (1:ℝ) else 0) / Fintype.card Ω := by
  classical
  simp [uniformMass, Nat.card_eq_fintype_card, Fintype.card_subtype, sum_boole]

theorem uniformMass_mono {Ω : Type*} [Fintype Ω] {P Q : Ω → Prop} (h : ∀ x, P x → Q x) :
    uniformMass P ≤ uniformMass Q := by
  classical
  rw [uniformMass_eq_sum, uniformMass_eq_sum]
  gcongr with x
  by_cases hp : P x
  · simp [hp, h x hp]
  · by_cases hq : Q x <;> simp [hp, hq]

theorem uniformMass_le_one {Ω : Type*} [Fintype Ω] (P : Ω → Prop) :
    uniformMass P ≤ 1 := by
  classical
  calc
    _ ≤ uniformMass (fun _ : Ω => True) := uniformMass_mono fun _ _ => trivial
    _ ≤ 1 := by simp [uniformMass_eq_sum, div_self_le_one]

theorem tileProb_eq_mass (c n : ℕ) : tileProb c n = uniformMass (@Tiles c n) := by
  simp [uniformMass, tileProb, pow_mul]

/-- A weighted count supported on good samples bounds the mass of bad samples
by its variance divided by its squared mean. -/
theorem mass_complement_mul_mean_sq_le {Ω I : Type*} [Fintype Ω] [Fintype I] [Nonempty Ω]
    (G : Ω → Prop) (P : I → Ω → Prop) (w : I → ℝ) (h : ∀ i x, P i x → G x) :
    (1 - uniformMass G) * (∑ i, w i * uniformMass (P i)) ^ 2 ≤
      (∑ i, ∑ j, w i * w j * uniformMass (fun x => P i x ∧ P j x)) -
        (∑ i, w i * uniformMass (P i)) ^ 2 := by
  classical
  let X (x : Ω) := ∑ i, if P i x then w i else 0
  let D : ℝ := Fintype.card Ω
  let M := ∑ i, w i * uniformMass (P i)
  have hD : 0 < D := Nat.cast_pos.mpr Fintype.card_pos
  have mass (P' : Ω → Prop) [DecidablePred P'] :
      D * uniformMass P' = ∑ x, if P' x then (1:ℝ) else 0 := by
    rw [uniformMass_eq_sum]
    exact mul_div_cancel₀ _ hD.ne'
  have hM : ∑ x, X x = D * M := by
    dsimp only [M, X]
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_left_comm, mass, mul_sum]
    simp only [mul_ite, mul_one, mul_zero]
  have hQ : ∑ x, X x ^ 2 = D *
      (∑ i, ∑ j, w i * w j * uniformMass (fun x => P i x ∧ P j x)) := by
    change (∑ x, (∑ i, if P i x then w i else 0)^2) = _
    simp_rw [sq, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [mul_left_comm, mass, mul_sum]
    apply sum_congr rfl
    intro x _
    by_cases hi : P i x <;> by_cases hj : P j x <;> simp [hi,hj]
  have hv : ∑ x, (X x - M)^2 = (∑ x, X x^2) - D * M^2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    simp only [← sum_mul, ← mul_sum, hM, D]
    ring
  have hb : (∑ x, if G x then 0 else M^2) ≤ ∑ x, (X x - M)^2 := by
    apply sum_le_sum
    intro x _
    by_cases hx : G x
    · simpa [hx] using sq_nonneg (X x - M)
    · have hz (i : I) : ¬ P i x := fun hi => hx (h i x hi)
      simp [hx, X, hz]
  have hs : (∑ x, if G x then 0 else M^2) = D * (1 - uniformMass G) * M^2 := by
    have he (x : Ω) : (if G x then 0 else M^2) = M^2 - (if G x then 1 else 0) * M^2 := by
      split <;> simp
    simp_rw [he, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_mul, ← mass]
    change D * M^2 - D * uniformMass G * M^2 = _
    ring
  rw [hs, hv, hQ] at hb
  change (1 - uniformMass G) * M ^ 2 ≤ _ - M ^ 2
  apply (le_of_mul_le_mul_left _ hD)
  linarith only [hb, mul_assoc D (1-uniformMass G) (M^2), mul_sub D
    (∑ i, ∑ j, w i * w j * uniformMass (fun x => P i x ∧ P j x)) (M^2)]

/-! ## Simple directed colour cycles -/

/-- A simple directed colour cycle together with its distinct tile indices. -/
abbrev CyclePair (n c q : ℕ) := (Fin (q + 1) ↪ Fin n) × (Fin (q + 1) ↪ Fin c)

/-- Each selected tile realizes the corresponding directed edge of the colour
cycle and has matching horizontal colours. -/
def cycleEvent {n c q : ℕ} (w : CyclePair n c q) (T : Fin n → Fin 4 → Fin c) : Prop :=
  ∀ j, T (w.1 j) 2 = w.2 j ∧ T (w.1 j) 0 = w.2 (j + 1) ∧
    T (w.1 j) 1 = T (w.1 j) 3

/-- A cycle event certifies a tiling. -/
theorem cycleEvent_tiles {n c q : ℕ} (w : CyclePair n c q) (T : Fin n → Fin 4 → Fin c)
    (h : cycleEvent w T) : Tiles T := by
  apply tiles_of_cycle T w.1
  intro j
  exact ⟨(h j).2.2, (h j).2.1.trans (h (j + 1)).1.symm⟩

/-- The south edge colour prescribed by the cycle, extended off its support. -/
def cycleSouth {n c q : ℕ} (w : CyclePair n c q) (i : Fin n) : Fin c :=
  w.2 (Function.invFun w.1 i)

/-- The north edge colour prescribed by the cycle, extended off its support. -/
def cycleNorth {n c q : ℕ} (w : CyclePair n c q) (i : Fin n) : Fin c :=
  w.2 (Function.invFun w.1 i + 1)

/-- A cycle is a prescription on the image of its tile indices. -/
theorem cycleEvent_as_prescribed {n c q : ℕ} (w : CyclePair n c q) :
    cycleEvent w = Prescribed (Finset.univ.image w.1) (cycleSouth w) (cycleNorth w) := by
  funext T
  apply propext
  constructor
  · intro h i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    simpa only [cycleSouth, cycleNorth, Function.leftInverse_invFun w.1.injective j] using h j
  · intro h j
    have hj : w.1 j ∈ Finset.univ.image w.1 :=
      Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    simpa only [cycleSouth, cycleNorth, Function.leftInverse_invFun w.1.injective j] using h (w.1 j) hj

/-- The mass of a prescription in the uniform distribution. -/
theorem uniformMass_prescribed {c n : ℕ} (hc : 0 < c)
    (U : Finset (Fin n)) (S N : Fin n → Fin c) :
    uniformMass (Prescribed U S N) = ((c : ℝ) ^ 3)⁻¹ ^ U.card := by
  unfold uniformMass
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← pow_mul]
  exact prescribed_prob hc U S N

/-- Exact mass of a cycle event. -/
theorem cycleEvent_mass {n c q : ℕ} (hc : 0 < c) (w : CyclePair n c q) :
    uniformMass (cycleEvent w) = ((c : ℝ) ^ 3)⁻¹ ^ (q + 1) := by
  rw [cycleEvent_as_prescribed, uniformMass_prescribed hc,
    Finset.card_image_of_injective _ w.1.injective, Finset.card_univ, Fintype.card_fin]

/-- Compatible prescriptions have the probability of the combined prescription. -/
theorem uniformMass_prescribed_pair_of_compatible {n c : ℕ} (hc : 0 < c)
    (U V : Finset (Fin n)) (S N S' N' : Fin n → Fin c)
    (h : ∀ i ∈ U, i ∈ V → S i = S' i ∧ N i = N' i) :
    uniformMass (fun T => Prescribed U S N T ∧ Prescribed V S' N' T) =
      ((c : ℝ) ^ 3)⁻¹ ^ (U ∪ V).card := by
  rw [show (fun T => Prescribed U S N T ∧ Prescribed V S' N' T) =
      Prescribed (U ∪ V) (fun i => if i ∈ U then S i else S' i)
        (fun i => if i ∈ U then N i else N' i) from
      funext (fun T => propext (prescribed_union_compatible U V S N S' N' h T))]
  exact uniformMass_prescribed hc _ _ _

/-- Incompatible prescriptions have probability zero. -/
theorem uniformMass_prescribed_pair_of_incompatible {n c : ℕ}
    (U V : Finset (Fin n)) (S N S' N' : Fin n → Fin c)
    (h : ¬ ∀ i ∈ U, i ∈ V → S i = S' i ∧ N i = N' i) :
    uniformMass (fun T => Prescribed U S N T ∧ Prescribed V S' N' T) = 0 := by
  have hempty : IsEmpty {T : Fin n → Fin 4 → Fin c //
      Prescribed U S N T ∧ Prescribed V S' N' T} := by
    constructor
    intro T
    apply h
    intro i hiU hiV
    obtain ⟨hs, hn, _⟩ := T.property.1 i hiU
    obtain ⟨hs', hn', _⟩ := T.property.2 i hiV
    exact ⟨hs.symm.trans hs', hn.symm.trans hn'⟩
  unfold uniformMass
  rw [Nat.card_eq_zero.mpr (Or.inl hempty), Nat.cast_zero, zero_div]

/-- The probability of simultaneous cycle events is bounded by one
prescription at every distinct tile index. -/
theorem cycleEvent_pair_mass_le {n c q r : ℕ} (hc : 0 < c)
    (w : CyclePair n c q) (z : CyclePair n c r) :
    uniformMass (fun T => cycleEvent w T ∧ cycleEvent z T) ≤
      ((c : ℝ) ^ 3)⁻¹ ^
        ((Finset.univ.image w.1) ∪ (Finset.univ.image z.1)).card := by
  rw [cycleEvent_as_prescribed w, cycleEvent_as_prescribed z]
  by_cases h : ∀ i ∈ Finset.univ.image w.1, i ∈ Finset.univ.image z.1 →
      cycleSouth w i = cycleSouth z i ∧ cycleNorth w i = cycleNorth z i
  · rw [uniformMass_prescribed_pair_of_compatible hc _ _ _ _ _ _ h]
  · rw [uniformMass_prescribed_pair_of_incompatible _ _ _ _ _ _ h]
    positivity

/-- Events prescribing disjoint tile indices are independent. -/
theorem cycleEvent_pair_mass_disjoint {n c q r : ℕ} (hc : 0 < c)
    (w : CyclePair n c q) (z : CyclePair n c r)
    (hd : Disjoint (Finset.univ.image w.1) (Finset.univ.image z.1)) :
    uniformMass (fun T => cycleEvent w T ∧ cycleEvent z T) =
      uniformMass (cycleEvent w) * uniformMass (cycleEvent z) := by
  rw [cycleEvent_as_prescribed w, cycleEvent_as_prescribed z]
  have h : ∀ i ∈ Finset.univ.image w.1, i ∈ Finset.univ.image z.1 →
      cycleSouth w i = cycleSouth z i ∧ cycleNorth w i = cycleNorth z i := by
    intro i hi hj
    exact (Finset.disjoint_left.mp hd hi hj).elim
  rw [uniformMass_prescribed_pair_of_compatible hc _ _ _ _ _ _ h,
    uniformMass_prescribed hc, uniformMass_prescribed hc,
    Finset.card_union_of_disjoint hd, pow_add]

/-! ## Rigidity of overlapping cycles -/

section
open scoped Fin.NatCast

/-- The set of elements visited by an injective cycle. -/
def cycleRange {k m : ℕ} (e : Fin k ↪ Fin m) : Finset (Fin m) :=
  Finset.univ.image e

theorem mem_cycleRange {k m : ℕ} {e : Fin k ↪ Fin m} {x : Fin m} :
    x ∈ cycleRange e ↔ ∃ j, e j = x := by
  simp only [cycleRange, Finset.mem_image, Finset.mem_univ, true_and]

theorem cycle_mem_range {k m : ℕ} (e : Fin k ↪ Fin m) (j : Fin k) :
    e j ∈ cycleRange e :=
  mem_cycleRange.mpr ⟨j, rfl⟩
theorem card_cycleRange {k m : ℕ} (e : Fin k ↪ Fin m) :
    (cycleRange e).card = k := by
  rw [cycleRange, Finset.card_image_of_injective _ e.injective, Finset.card_univ,
    Fintype.card_fin]

section SharedTile

variable {q r n c : ℕ}
variable {i : Fin (q + 1) ↪ Fin n} {v : Fin (q + 1) ↪ Fin c}
variable {i' : Fin (r + 1) ↪ Fin n} {v' : Fin (r + 1) ↪ Fin c}
variable {s p : Fin n → Fin c}

/-- The union of the visited colours is exactly the image of the union of the
visited tiles under their south-edge map. -/
theorem cycle_union_colour_eq_image
    (hs : ∀ a, s (i a) = v a) (hs' : ∀ b, s (i' b) = v' b) :
    cycleRange v ∪ cycleRange v' = (cycleRange i ∪ cycleRange i').image s := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨a, rfl⟩ := mem_cycleRange.mp hx
      exact Finset.mem_image.mpr
        ⟨i a, Finset.mem_union_left _ (cycle_mem_range i a), hs a⟩
    · obtain ⟨b, rfl⟩ := mem_cycleRange.mp hx
      exact Finset.mem_image.mpr
        ⟨i' b, Finset.mem_union_right _ (cycle_mem_range i' b), hs' b⟩
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨a, rfl⟩ := mem_cycleRange.mp hy
      rw [hs a]
      exact Finset.mem_union_left _ (cycle_mem_range v a)
    · obtain ⟨b, rfl⟩ := mem_cycleRange.mp hy
      rw [hs' b]
      exact Finset.mem_union_right _ (cycle_mem_range v' b)

/-- Compatible cycles cannot visit more distinct south colours than tiles. -/
theorem cycle_union_colour_card_le
    (hs : ∀ a, s (i a) = v a) (hs' : ∀ b, s (i' b) = v' b) :
    (cycleRange v ∪ cycleRange v').card ≤ (cycleRange i ∪ cycleRange i').card := by
  rw [cycle_union_colour_eq_image hs hs']
  exact Finset.card_image_le

/-- Equality in the preceding cardinality comparison makes the south-edge map
injective on the entire union of the visited tiles. -/
theorem cycle_south_injOn_of_card_eq
    (hs : ∀ a, s (i a) = v a) (hs' : ∀ b, s (i' b) = v' b)
    (hcard : (cycleRange v ∪ cycleRange v').card = (cycleRange i ∪ cycleRange i').card) :
    Set.InjOn s (↑(cycleRange i ∪ cycleRange i') : Set (Fin n)) := by
  rw [cycle_union_colour_eq_image hs hs'] at hcard
  exact Finset.card_image_iff.mp hcard

/-- When south colours distinguish all visited tiles, agreement on one tile
forces agreement on its successor. -/
theorem cycle_successor_eq_of_south_injOn
    (h : ∀ a, s (i a) = v a ∧ p (i a) = v (a + 1))
    (h' : ∀ b, s (i' b) = v' b ∧ p (i' b) = v' (b + 1))
    (hinj : Set.InjOn s (↑(cycleRange i ∪ cycleRange i') : Set (Fin n)))
    {a : Fin (q + 1)} {b : Fin (r + 1)} (hab : i a = i' b) :
    i (a + 1) = i' (b + 1) := by
  apply hinj
    (Finset.mem_union_left _ (cycle_mem_range i (a + 1)))
    (Finset.mem_union_right _ (cycle_mem_range i' (b + 1)))
  calc
    s (i (a + 1)) = v (a + 1) := (h _).1
    _ = p (i a) := (h a).2.symm
    _ = p (i' b) := congrArg p hab
    _ = v' (b + 1) := (h' b).2
    _ = s (i' (b + 1)) := (h' _).1.symm

/-- Agreement propagates through any natural number of cyclic successor steps. -/
theorem cycle_shift_eq_of_south_injOn
    (h : ∀ a, s (i a) = v a ∧ p (i a) = v (a + 1))
    (h' : ∀ b, s (i' b) = v' b ∧ p (i' b) = v' (b + 1))
    (hinj : Set.InjOn s (↑(cycleRange i ∪ cycleRange i') : Set (Fin n)))
    {a : Fin (q + 1)} {b : Fin (r + 1)} (hab : i a = i' b) (k : ℕ) :
    i (a + (k : Fin (q + 1))) = i' (b + (k : Fin (r + 1))) := by
  induction k with
  | zero => simpa only [Nat.cast_zero, add_zero] using hab
  | succ k ih =>
    simpa only [Nat.cast_succ, add_assoc] using
      cycle_successor_eq_of_south_injOn h h' hinj ih

/-- From a common tile, subsequent cyclic steps visit every tile of the first
cycle and hence every such tile also belongs to the second cycle. -/
theorem cycle_range_subset_of_south_injOn
    (h : ∀ a, s (i a) = v a ∧ p (i a) = v (a + 1))
    (h' : ∀ b, s (i' b) = v' b ∧ p (i' b) = v' (b + 1))
    (hinj : Set.InjOn s (↑(cycleRange i ∪ cycleRange i') : Set (Fin n)))
    (hov : ∃ a b, i a = i' b) : cycleRange i ⊆ cycleRange i' := by
  obtain ⟨a, b, hab⟩ := hov
  intro x hx
  obtain ⟨d, rfl⟩ := mem_cycleRange.mp hx
  let k : ℕ := (d - a).val
  have hk := cycle_shift_eq_of_south_injOn h h' hinj hab k
  have had : a + (k : Fin (q + 1)) = d := by
    dsimp only [k]
    rw [Fin.cast_val_eq_self]
    abel
  rw [had] at hk
  exact mem_cycleRange.mpr ⟨b + (k : Fin (r + 1)), hk.symm⟩

/-- Two compatible, overlapping cycles with as many south colours as tiles in
their union visit precisely the same set of tiles. -/
theorem cycle_union_ranges_eq_of_overlap
    (h : ∀ a, s (i a) = v a ∧ p (i a) = v (a + 1))
    (h' : ∀ b, s (i' b) = v' b ∧ p (i' b) = v' (b + 1))
    (hov : ∃ a b, i a = i' b)
    (hcard : (cycleRange v ∪ cycleRange v').card = (cycleRange i ∪ cycleRange i').card) :
    cycleRange i = cycleRange i' := by
  have hinj := cycle_south_injOn_of_card_eq (fun a => (h a).1) (fun b => (h' b).1) hcard
  apply Finset.Subset.antisymm
  · exact cycle_range_subset_of_south_injOn h h' hinj hov
  · have hinj' : Set.InjOn s (↑(cycleRange i' ∪ cycleRange i) : Set (Fin n)) := by
      rw [Finset.union_comm]
      exact hinj
    obtain ⟨a, b, hab⟩ := hov
    exact cycle_range_subset_of_south_injOn h' h hinj' ⟨b, a, hab.symm⟩

/-- The equal-cardinality overlapping cycles necessarily have equal lengths. -/
theorem cycle_length_eq_of_overlap
    (h : ∀ a, s (i a) = v a ∧ p (i a) = v (a + 1))
    (h' : ∀ b, s (i' b) = v' b ∧ p (i' b) = v' (b + 1))
    (hov : ∃ a b, i a = i' b)
    (hcard : (cycleRange v ∪ cycleRange v').card = (cycleRange i ∪ cycleRange i').card) :
    q = r := by
  have hr := cycle_union_ranges_eq_of_overlap h h' hov hcard
  have he := congrArg Finset.card hr
  rw [card_cycleRange, card_cycleRange] at he
  omega

end SharedTile

/-- An injective cycle with its index rotated by `z`. -/
def rotateCycleEmbedding {q m : ℕ} (e : Fin (q + 1) ↪ Fin m) (z : Fin (q + 1)) :
    Fin (q + 1) ↪ Fin m where
  toFun a := e (z + a)
  inj' := fun _ _ hab => add_left_cancel (e.injective hab)

/-- The candidate rotations of the pair of tile and colour embeddings. -/
def cycleRotations {q n c : ℕ} (i : Fin (q + 1) ↪ Fin n) (v : Fin (q + 1) ↪ Fin c) :
    Finset ((Fin (q + 1) ↪ Fin n) × (Fin (q + 1) ↪ Fin c)) := by
  classical
  exact Finset.univ.image (fun z : Fin (q + 1) =>
    (rotateCycleEmbedding i z, rotateCycleEmbedding v z))

/-- A cycle pair of length `q+1` has at most `q+1` rotations. -/
theorem card_cycleRotations_le {q n c : ℕ}
    (i : Fin (q + 1) ↪ Fin n) (v : Fin (q + 1) ↪ Fin c) :
    (cycleRotations i v).card ≤ q + 1 := by
  classical
  unfold cycleRotations
  exact Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])

section EqualLength

variable {q n c : ℕ}
variable {i i' : Fin (q + 1) ↪ Fin n} {v v' : Fin (q + 1) ↪ Fin c}
variable {s p : Fin n → Fin c}

/-- Equality of union cardinalities for compatible overlapping cycles forces a
common rotation of both embeddings. -/
theorem cycle_rotation_of_overlap
    (h : ∀ a, s (i a) = v a ∧ p (i a) = v (a + 1))
    (h' : ∀ b, s (i' b) = v' b ∧ p (i' b) = v' (b + 1))
    (hov : ∃ a b, i a = i' b)
    (hcard : (cycleRange v ∪ cycleRange v').card = (cycleRange i ∪ cycleRange i').card) :
    ∃ z, ∀ b, i' b = i (z + b) ∧ v' b = v (z + b) := by
  have hr := cycle_union_ranges_eq_of_overlap h h' hov hcard
  have hz : i' 0 ∈ cycleRange i := hr.symm ▸ cycle_mem_range i' 0
  obtain ⟨z, hz⟩ := mem_cycleRange.mp hz
  have hinj := cycle_south_injOn_of_card_eq (fun a => (h a).1) (fun b => (h' b).1) hcard
  refine ⟨z, fun b => ?_⟩
  have he : i' b = i (z + b) := by
    simpa only [Fin.cast_val_eq_self, zero_add] using
      (cycle_shift_eq_of_south_injOn h h' hinj hz b.val).symm
  refine ⟨he, ?_⟩
  calc
    v' b = s (i' b) := (h' b).1.symm
    _ = s (i (z + b)) := congrArg s he
    _ = v (z + b) := (h (z + b)).1

/-- Compatible overlapping pairs of equal union cardinality belong to the
finite rotation family. -/
theorem cycle_pair_mem_rotations_of_overlap
    (h : ∀ a, s (i a) = v a ∧ p (i a) = v (a + 1))
    (h' : ∀ b, s (i' b) = v' b ∧ p (i' b) = v' (b + 1))
    (hov : ∃ a b, i a = i' b)
    (hcard : (cycleRange v ∪ cycleRange v').card = (cycleRange i ∪ cycleRange i').card) :
    (i', v') ∈ cycleRotations i v := by
  classical
  obtain ⟨z, hz⟩ := cycle_rotation_of_overlap h h' hov hcard
  unfold cycleRotations
  apply Finset.mem_image.mpr
  refine ⟨z, Finset.mem_univ _, Prod.ext ?_ ?_⟩
  · apply Function.Embedding.ext
    intro b
    exact (hz b).1.symm
  · apply Function.Embedding.ext
    intro b
    exact (hz b).2.symm

end EqualLength

/-- Compatible overlapping witnesses of equal union cardinalities. The event
requires both cycles to use the specified tile and colour embeddings. -/
def SameCycle {q r n c : ℕ}
    (w : CyclePair n c q)
    (z : CyclePair n c r) : Prop :=
  (∃ T, cycleEvent w T ∧ cycleEvent z T) ∧
  (∃ a b, w.1 a = z.1 b) ∧
  (cycleRange w.2 ∪ cycleRange z.2).card = (cycleRange w.1 ∪ cycleRange z.1).card

/-- All witnesses of a specified length representing the same cycle as `w`. -/
noncomputable def sameCyclePartners {q n c : ℕ} (r : ℕ)
    (w : CyclePair n c q) :
    Finset (CyclePair n c r) := by
  classical
  exact Finset.univ.filter (SameCycle w)

theorem mem_sameCyclePartners {q r n c : ℕ}
    {w : CyclePair n c q}
    {z : CyclePair n c r} :
    z ∈ sameCyclePartners r w ↔ SameCycle w z := by
  classical
  simp only [sameCyclePartners, Finset.mem_filter, Finset.mem_univ, true_and]

/-- For a fixed witness, there are at most its length many compatible
overlapping witnesses without a colour deficit, and none of another length. -/
theorem card_sameCyclePartners_le {q r n c : ℕ}
    (w : CyclePair n c q) :
    (sameCyclePartners r w).card ≤ if q = r then q + 1 else 0 := by
  classical
  by_cases hqr : q = r
  · subst r
    rw [if_pos rfl]
    refine (Finset.card_le_card ?_).trans (card_cycleRotations_le w.1 w.2)
    intro z hz
    obtain ⟨⟨T, h, h'⟩, hov, hcard⟩ := mem_sameCyclePartners.mp hz
    exact cycle_pair_mem_rotations_of_overlap
      (s := fun x => T x 2) (p := fun x => T x 0)
      (fun a => ⟨(h a).1, (h a).2.1⟩) (fun b => ⟨(h' b).1, (h' b).2.1⟩) hov hcard
  · rw [if_neg hqr]
    have hempty : sameCyclePartners r w = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨⟨T, h, h'⟩, hov, hcard⟩ := mem_sameCyclePartners.mp hz
      exact hqr (cycle_length_eq_of_overlap
        (s := fun x => T x 2) (p := fun x => T x 0)
        (fun a => ⟨(h a).1, (h a).2.1⟩) (fun b => ⟨(h' b).1, (h' b).2.1⟩) hov hcard)
    rw [hempty, Finset.card_empty]

end

/-! ## Counting pairs by their supports -/

/-- Pairs of embeddings with a given combined support can be encoded by the
support and two functions into its increasing enumeration. -/
theorem card_embedding_pairs_union {a b m : ℕ} (k : ℕ) :
    (univ.filter (fun e : (Fin a ↪ Fin m) × (Fin b ↪ Fin m) =>
      ((univ.image e.1) ∪ (univ.image e.2)).card = k)).card ≤
      m ^ k * k ^ (a+b) := by
  classical
  let A := (univ.filter (fun e : (Fin a ↪ Fin m) × (Fin b ↪ Fin m) =>
      ((univ.image e.1) ∪ (univ.image e.2)).card = k))
  let U (e : A) := univ.image e.val.1 ∪ univ.image e.val.2
  have hU (e : A) : (U e).card = k := (mem_filter.mp e.property).2
  let E (e : A) := (U e).orderIsoOfFin (hU e)
  let f (e : A) : (powersetCard k (univ : Finset (Fin m))) ×
      (Fin a → Fin k) × (Fin b → Fin k) :=
    (⟨U e, mem_powersetCard.mpr ⟨subset_univ _, hU e⟩⟩,
      fun j => (E e).symm ⟨e.val.1 j, mem_union_left _ (mem_image_of_mem _ (mem_univ j))⟩,
      fun j => (E e).symm ⟨e.val.2 j, mem_union_right _ (mem_image_of_mem _ (mem_univ j))⟩)
  have hf : Function.Injective f := by
    intro x y h
    have hset : U x = U y := congrArg (fun z => z.1.val) h
    have elem (i : Fin k) : ((E x i : U x) : Fin m) = ((E y i : U y) : Fin m) := by
      have eq_enum (s t : Finset (Fin m)) (hs : s.card = k) (ht : t.card = k) (e : s = t) :
          s.orderEmbOfFin hs i = t.orderEmbOfFin ht i := by subst t; rfl
      exact eq_enum _ _ (hU x) (hU y) hset
    apply Subtype.ext
    apply Prod.ext
    · apply Function.Embedding.ext
      intro i
      have hi := congrArg (fun z => z.2.1 i) h
      have he := (elem _).trans (congrArg (fun j => ((E y j : U y) : Fin m)) hi)
      simpa [f] using he
    · apply Function.Embedding.ext
      intro i
      have hi := congrArg (fun z => z.2.2 i) h
      have he := (elem _).trans (congrArg (fun j => ((E y j : U y) : Fin m)) hi)
      simpa [f] using he
  calc
    _ = Fintype.card A := (Fintype.card_coe _).symm
    _ ≤ _ := Fintype.card_le_of_injective f hf
    _ = m.choose k * k^(a+b) := by simp [Fintype.card_prod, pow_add]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)

/-- Number of distinct elements in the two images. -/
def unionSize {a b m : ℕ} (e : (Fin a ↪ Fin m) × (Fin b ↪ Fin m)) : ℕ :=
  (univ.image e.1 ∪ univ.image e.2).card

/-- Number of ordered pairs of embeddings whose combined support has size `k`. -/
def supportCount (a b m k : ℕ) : ℕ :=
  (univ.filter (fun e : (Fin a ↪ Fin m) × (Fin b ↪ Fin m) => unionSize e = k)).card

theorem sum_unionSize {a b m : ℕ} (f : ℕ → ℝ) :
    (∑ e : (Fin a ↪ Fin m) × (Fin b ↪ Fin m), f (unionSize e)) =
      ∑ k ∈ range (a+b+1), (supportCount a b m k : ℝ) * f k := by
  classical
  have h (e : (Fin a ↪ Fin m) × (Fin b ↪ Fin m)) (_ : e ∈ univ) :
      unionSize e ∈ range (a+b+1) := by
    have he := card_union_le (univ.image e.1) (univ.image e.2)
    simpa [unionSize, Nat.lt_succ_iff, card_image_of_injective,
      e.1.injective, e.2.injective] using he
  simpa [supportCount, nsmul_eq_mul] using (sum_fiberwise_of_maps_to' h f).symm

theorem supportCount_le (a b m k : ℕ) :
    (supportCount a b m k : ℝ) ≤ (m : ℝ)^k * k^(a+b) := by
  exact_mod_cast card_embedding_pairs_union (a:=a) (b:=b) (m:=m) k

/-- A pair that shares indices and uses fewer colours than tiles loses
at least one power of the number of colours. -/
theorem sparse_support_term {n c : ℕ} (a b u t : ℕ) {l : ℝ} (hl : 0 ≤ l)
    (hc : 1 ≤ c) (hn : (n : ℝ) ≤ l * c^2) :
    (supportCount a b n u : ℝ) * (supportCount a b c t : ℝ) *
      (if t < u then ((c:ℝ)^3)⁻¹ ^ u else 0) ≤
      (l^u * u^(a+b) * t^(a+b)) / (c : ℝ) := by
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hcpos : 0 < (c : ℝ) := by positivity
  by_cases ht : t < u
  · rw [if_pos ht, inv_pow, ← pow_mul, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hcpos]
    have hpow : (c:ℝ)^(2*u+t+1) ≤ (c:ℝ)^(3*u) :=
      pow_le_pow_right₀ hc' (by omega)
    calc
      _ ≤ ((l * (c:ℝ)^2)^u * (u:ℝ)^(a+b)) * ((c:ℝ)^t * (t:ℝ)^(a+b)) * c := by
        gcongr
        · exact (supportCount_le a b n u).trans (by gcongr)
        · exact supportCount_le a b c t
      _ = (l^u * (u:ℝ)^(a+b) * (t:ℝ)^(a+b)) * (c:ℝ)^(2*u+t+1) := by
        rw [mul_pow, ← pow_mul, pow_succ, pow_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  · simp only [if_neg ht, mul_zero]
    positivity

/-- Summing over the two support sizes bounds the total mass of
all pairs with fewer distinct colours than distinct tile indices. -/
theorem sparse_cycle_pairs_le {n c : ℕ} (a b : ℕ) {l : ℝ} (hl : 0 ≤ l)
    (hc : 1 ≤ c) (hn : (n : ℝ) ≤ l * c^2) :
    (∑ w : (Fin a ↪ Fin n) × (Fin a ↪ Fin c),
      ∑ z : (Fin b ↪ Fin n) × (Fin b ↪ Fin c),
        if unionSize (w.2, z.2) < unionSize (w.1, z.1)
        then ((c:ℝ)^3)⁻¹ ^ unionSize (w.1, z.1) else 0) ≤
    (∑ u ∈ range (a+b+1), ∑ t ∈ range (a+b+1),
      l^u * (u:ℝ)^(a+b) * (t:ℝ)^(a+b)) / (c : ℝ) := by
  classical
  let F (u t : ℕ) : ℝ := if t < u then ((c:ℝ)^3)⁻¹^u else 0
  have hswap (f : (Fin a ↪ Fin n) → (Fin a ↪ Fin c) →
      (Fin b ↪ Fin n) → (Fin b ↪ Fin c) → ℝ) :
      (∑ w : (Fin a ↪ Fin n) × (Fin a ↪ Fin c),
        ∑ z : (Fin b ↪ Fin n) × (Fin b ↪ Fin c), f w.1 w.2 z.1 z.2) =
      ∑ i : (Fin a ↪ Fin n) × (Fin b ↪ Fin n),
        ∑ v : (Fin a ↪ Fin c) × (Fin b ↪ Fin c), f i.1 v.1 i.2 v.2 := by
    simp only [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
  rw [hswap (fun i v j y => F (unionSize (i,j)) (unionSize (v,y)))]
  rw [sum_unionSize (fun u => ∑ v : (Fin a ↪ Fin c) × (Fin b ↪ Fin c), F u (unionSize v))]
  have hinner (u : ℕ) := sum_unionSize (a:=a) (b:=b) (m:=c) (F u)
  simp_rw [hinner, mul_sum, sum_div]
  apply sum_le_sum
  intro u _
  apply sum_le_sum
  intro t _
  rw [← mul_assoc]
  exact sparse_support_term a b u t hl hc hn

/-! ## Joint probabilities at fixed lengths -/

theorem uniformMass_nonneg {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : 0 ≤ uniformMass P := by
  unfold uniformMass
  positivity

/-- A joint event is bounded by its independent contribution, its possible
rotation, and the lower-dimensional support contribution. -/
theorem cycleEvent_joint_bound {n c q r : ℕ} (hc : 0 < c)
    (w : CyclePair n c q) (z : CyclePair n c r) :
    uniformMass (fun T => cycleEvent w T ∧ cycleEvent z T) ≤
      uniformMass (cycleEvent w) * uniformMass (cycleEvent z) +
      (if z ∈ sameCyclePartners r w then uniformMass (cycleEvent w) else 0) +
      (if unionSize (w.2,z.2) < unionSize (w.1,z.1)
        then ((c:ℝ)^3)⁻¹^unionSize (w.1,z.1) else 0) := by
  classical
  have hm := uniformMass_nonneg (cycleEvent w)
  have hz := uniformMass_nonneg (cycleEvent z)
  have hs : 0 ≤ (if z ∈ sameCyclePartners r w then uniformMass (cycleEvent w) else 0) := by
    split <;> positivity
  have he : 0 ≤ (if unionSize (w.2,z.2) < unionSize (w.1,z.1)
      then ((c:ℝ)^3)⁻¹^unionSize (w.1,z.1) else 0) := by split <;> positivity
  by_cases hd : Disjoint (cycleRange w.1) (cycleRange z.1)
  · rw [cycleEvent_pair_mass_disjoint hc w z hd]
    linarith
  by_cases hx : ∃ T, cycleEvent w T ∧ cycleEvent z T
  · obtain ⟨T,hw, hz'⟩ := hx
    have ht : unionSize (w.2,z.2) ≤ unionSize (w.1,z.1) :=
      cycle_union_colour_card_le (s := fun i => T i 2) (fun j => (hw j).1) (fun j => (hz' j).1)
    rcases lt_or_eq_of_le ht with lt | eq
    · rw [if_pos lt]
      exact (cycleEvent_pair_mass_le hc w z).trans (le_add_of_nonneg_left (by positivity))
    · obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp hd
      obtain ⟨a,ha⟩ := mem_cycleRange.mp hi
      obtain ⟨b,hb⟩ := mem_cycleRange.mp hj
      have hmem : z ∈ sameCyclePartners r w :=
        mem_sameCyclePartners.mpr ⟨⟨T,hw,hz'⟩, ⟨a,b,ha.trans hb.symm⟩,eq⟩
      rw [if_pos hmem]
      exact (uniformMass_mono (fun _ h => h.1)).trans (by linarith [mul_nonneg hm hz])
  · have hn (T) : ¬ (cycleEvent w T ∧ cycleEvent z T) := fun h => hx ⟨T,h⟩
    rw [uniformMass_eq_sum]
    simp only [if_neg (hn _), sum_const_zero, zero_div]
    positivity

theorem sum_rotated_mass_le {n c q r : ℕ} (w : CyclePair n c q) :
    (∑ z : CyclePair n c r, if z ∈ sameCyclePartners r w then uniformMass (cycleEvent w) else 0) ≤
      (if q = r then (q+1 : ℝ) else 0) * uniformMass (cycleEvent w) := by
  classical
  rw [← sum_filter]
  simp only [sum_const, nsmul_eq_mul]
  rw [show univ.filter (fun z => z ∈ sameCyclePartners r w) = sameCyclePartners r w by ext z; simp]
  apply mul_le_mul_of_nonneg_right _ (uniformMass_nonneg _)
  have h := card_sameCyclePartners_le (r:=r) w
  split <;> rename_i hh <;> simp [hh] at * <;> exact_mod_cast h

/-- The total joint mass for fixed lengths has a product term, a diagonal
rotation term and a remainder tending to zero. -/
theorem cycle_pair_secondMoment_le {l : ℝ} (hl : 1 ≤ l) (q r : ℕ) :
    ∃ C : ℝ, ∀ᶠ c : ℕ in atTop,
      let n := ⌊l * (c : ℝ)^2⌋₊
      (∑ w : CyclePair n c q, ∑ z : CyclePair n c r,
        uniformMass (fun T => cycleEvent w T ∧ cycleEvent z T)) ≤
      (∑ w : CyclePair n c q, uniformMass (cycleEvent w)) *
        (∑ z : CyclePair n c r, uniformMass (cycleEvent z)) +
      (if q = r then (q+1 : ℝ) * (∑ w : CyclePair n c q, uniformMass (cycleEvent w)) else 0) +
      C / (c : ℝ) := by
  classical
  refine ⟨∑ u ∈ range (q+1+(r+1)+1), ∑ t ∈ range (q+1+(r+1)+1),
    l^u * (u:ℝ)^(q+1+(r+1)) * (t:ℝ)^(q+1+(r+1)), ?_⟩
  filter_upwards [eventually_ge_atTop 1] with c hc
  let n := ⌊l * (c : ℝ)^2⌋₊
  change (∑ w : CyclePair n c q, ∑ z : CyclePair n c r, _) ≤ _
  have h := sum_le_sum (s:=univ) (fun (w : CyclePair n c q) _ =>
    sum_le_sum (s:=univ) (fun (z : CyclePair n c r) _ => cycleEvent_joint_bound hc w z))
  simp only [sum_add_distrib] at h
  have h₁ : (∑ w : CyclePair n c q, ∑ z : CyclePair n c r,
      uniformMass (cycleEvent w) * uniformMass (cycleEvent z)) =
      (∑ w : CyclePair n c q, uniformMass (cycleEvent w)) *
        (∑ z : CyclePair n c r, uniformMass (cycleEvent z)) := by
    simp_rw [← mul_sum, ← sum_mul]
  have h₂ := sum_le_sum (s:=univ) (fun (w : CyclePair n c q) _ => sum_rotated_mass_le (r:=r) w)
  rw [← mul_sum] at h₂
  have hl' : 0 ≤ l := zero_le_one.trans hl
  have h₃ := sparse_cycle_pairs_le (n:=n) (q+1) (r+1) hl' hc (Nat.floor_le (by positivity))
  rw [h₁] at h
  by_cases eq : q = r
  · simp only [if_pos eq] at h₂ ⊢
    exact h.trans (add_le_add (add_le_add le_rfl h₂) h₃)
  · simp only [if_neg eq, zero_mul] at h₂ ⊢
    exact h.trans (add_le_add (add_le_add le_rfl h₂) h₃)

/-! ## Limits of the truncated means -/

/-- The mean number of directed cycles of lengths at most `K`, counted modulo rotation. -/
def cycleMean (l : ℝ) (K c : ℕ) : ℝ :=
  ∑ q ∈ Finset.range K,
    ((⌊l * (c : ℝ)^2⌋₊ : ℕ).descFactorial (q+1) : ℝ) *
      (c.descFactorial (q+1) : ℝ) / ((c:ℝ)^(3*(q+1)) * (q+1 : ℝ))

/-- Taking a natural floor changes the scaled quantity by at most one unit before rescaling. -/
lemma scaled_natFloor_tendsto (l : ℝ) (hl : 0 ≤ l) :
    Tendsto (fun c : ℕ => (⌊l * (c : ℝ)^2⌋₊ : ℝ) / (c : ℝ)^2)
      atTop (𝓝 l) := by
  have hd : Tendsto (fun c : ℕ => (c : ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (n := 2) (by decide)).comp tendsto_natCast_atTop_atTop
  have hconst : Tendsto (fun _ : ℕ => l) atTop (𝓝 l) := tendsto_const_nhds
  have hlow : Tendsto (fun c : ℕ => l - 1 / (c : ℝ)^2) atTop (𝓝 l) := by
    simpa only [sub_zero] using hconst.sub (hd.const_div_atTop 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hconst ?_ ?_
  · filter_upwards [hd.eventually_gt_atTop 0] with c hc
    calc
      l - 1 / (c : ℝ)^2 = (l * (c : ℝ)^2 - 1) / (c : ℝ)^2 := by
        rw [sub_div, mul_div_cancel_right₀ l (ne_of_gt hc)]
      _ ≤ (⌊l * (c : ℝ)^2⌋₊ : ℝ) / (c : ℝ)^2 :=
        div_le_div_of_nonneg_right
          (sub_le_iff_le_add.mpr (Nat.lt_floor_add_one (l * (c : ℝ)^2)).le) hc.le
  · filter_upwards [hd.eventually_gt_atTop 0] with c hc
    exact (div_le_iff₀ hc).mpr (Nat.floor_le (mul_nonneg hl (sq_nonneg _)))

/-- A fixed falling factorial has the same scaled limit as the corresponding power. -/
lemma scaled_descFactorial_tendsto
    (n : ℕ → ℕ) (d : ℕ → ℝ) (a : ℝ)
    (hn : Tendsto n atTop atTop) (hd : Tendsto d atTop atTop)
    (h : Tendsto (fun c => (n c : ℝ) / d c) atTop (𝓝 a)) (q : ℕ) :
    Tendsto (fun c => (Nat.descFactorial (n c) q : ℝ) / (d c)^q)
      atTop (𝓝 (a^q)) := by
  induction q with
  | zero =>
    simpa only [Nat.descFactorial_zero, Nat.cast_one, pow_zero, div_one] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  | succ q ih =>
    have hfactor : Tendsto (fun c => ((n c - q : ℕ) : ℝ) / d c) atTop (𝓝 a) := by
      have ht : Tendsto (fun c => (n c : ℝ) / d c - (q : ℝ) / d c) atTop (𝓝 a) := by
        simpa only [sub_zero] using h.sub (hd.const_div_atTop (q : ℝ))
      refine ht.congr' ?_
      filter_upwards [hn.eventually_ge_atTop q] with c hq
      show (n c : ℝ) / d c - (q : ℝ) / d c = ((n c - q : ℕ) : ℝ) / d c
      rw [Nat.cast_sub hq, sub_div]
    rw [pow_succ, mul_comm (a ^ q) a]
    refine (hfactor.mul ih).congr ?_
    intro c
    rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ, div_mul_div_comm,
      mul_comm (d c) ((d c)^q)]

/-- For fixed truncation length, the cycle mean tends to a truncated logarithmic series. -/
theorem cycleMean_tendsto (l : ℝ) (hl : 1 ≤ l) (K : ℕ) :
    Tendsto (cycleMean l K) atTop
      (𝓝 (∑ q ∈ Finset.range K, l^(q+1) / (q+1 : ℝ))) := by
  have hc : Tendsto (fun c : ℕ => (c : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hd : Tendsto (fun c : ℕ => (c : ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (n := 2) (by decide)).comp hc
  have hn : Tendsto (fun c : ℕ => ⌊l * (c : ℝ)^2⌋₊) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with c h
    apply Nat.le_floor
    have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast h
    calc
      (c : ℝ) = c * 1 := by rw [mul_one]
      _ ≤ c * (c : ℝ) := mul_le_mul_of_nonneg_left hc1 (Nat.cast_nonneg c)
      _ = (c : ℝ)^2 := by rw [pow_two]
      _ ≤ l * (c : ℝ)^2 := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hl (sq_nonneg (c : ℝ))
  have hcc : Tendsto (fun c : ℕ => (c : ℝ) / (c : ℝ)) atTop (𝓝 1) := by
    refine (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with c hc0
    exact (div_self (Nat.cast_ne_zero.mpr hc0)).symm
  unfold cycleMean
  refine tendsto_finsetSum _ fun q _ => ?_
  have h₁ := scaled_descFactorial_tendsto _ _ l hn hd
    (scaled_natFloor_tendsto l (zero_le_one.trans hl)) (q+1)
  have h₂ := scaled_descFactorial_tendsto _ _ 1 tendsto_id hc hcc (q+1)
  have ht := (h₁.mul h₂).div_const (q+1 : ℝ)
  rw [one_pow, mul_one] at ht
  refine ht.congr ?_
  intro c
  rw [div_mul_div_comm, div_div, ← pow_mul, ← pow_add]
  have hex : 2*(q+1)+(q+1) = 3*(q+1) := by omega
  rw [hex, id_eq]

/-- At and above unit density, the limiting cycle means diverge with the truncation length. -/
theorem cycleMean_limit_tendsto_atTop (l : ℝ) (hl : 1 ≤ l) :
    Tendsto (fun K : ℕ => ∑ q ∈ Finset.range K, l^(q+1) / (q+1 : ℝ)) atTop atTop := by
  have ht : Tendsto (fun K : ℕ => Real.log ((K+1 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  refine tendsto_atTop_mono (fun K => ?_) ht
  calc
    Real.log ((K+1 : ℕ) : ℝ) ≤ (harmonic K : ℝ) :=
      log_add_one_le_harmonic K
    _ = ∑ q ∈ Finset.range K, 1 / (q+1 : ℝ) := by
      simp [harmonic, one_div]
    _ ≤ ∑ q ∈ Finset.range K, l^(q+1) / (q+1 : ℝ) := by
      apply Finset.sum_le_sum
      intro q _
      exact div_le_div_of_nonneg_right (one_le_pow₀ hl) (by positivity)

/-- A truncated cycle second-moment estimate forces the tiling probability to tend to one. -/
theorem tileProb_tendsto_one_of_cycleMean_bound
    (l : ℝ) (hl : 1 ≤ l)
    (hp : ∀ᶠ c : ℕ in atTop, tileProb c ⌊l * (c:ℝ)^2⌋₊ ≤ 1)
    (hbound : ∀ K : ℕ, ∃ C : ℝ, ∀ᶠ c : ℕ in atTop,
      (1 - tileProb c ⌊l * (c:ℝ)^2⌋₊) * cycleMean l K c ^ 2 ≤
        cycleMean l K c + C / (c : ℝ)) :
    Tendsto (fun c : ℕ => tileProb c ⌊l * (c:ℝ)^2⌋₊) atTop (𝓝 1) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨K, hK⟩ := ((cycleMean_limit_tendsto_atTop l hl).eventually_gt_atTop
      (1 / (1-a))).exists
    let M : ℝ := ∑ q ∈ Finset.range K, l^(q+1) / (q+1 : ℝ)
    have hε : 0 < 1-a := sub_pos.mpr ha
    have hM0 : 0 < M := (one_div_pos.mpr hε).trans hK
    have hM1 : 1 < (1-a) * M := by
      have h := (div_lt_iff₀ hε).mp hK
      rw [mul_comm]
      exact h
    have hM2 : M < (1-a)*M^2 := by
      calc
        M = 1 * M := (one_mul M).symm
        _ < ((1-a)*M)*M := mul_lt_mul_of_pos_right hM1 hM0
        _ = (1-a)*M^2 := by rw [pow_two, mul_assoc]
    obtain ⟨C, hC⟩ := hbound K
    have hmean : Tendsto (cycleMean l K) atTop (𝓝 M) := cycleMean_tendsto l hl K
    have hc : Tendsto (fun c : ℕ => C / (c:ℝ)) atTop (𝓝 0) :=
      tendsto_natCast_atTop_atTop.const_div_atTop C
    have hlhs : Tendsto (fun c : ℕ => cycleMean l K c + C / (c : ℝ)) atTop (𝓝 M) := by
      simpa only [add_zero] using hmean.add hc
    have hrhs : Tendsto (fun c : ℕ => (1-a)*cycleMean l K c^2) atTop (𝓝 ((1-a)*M^2)) :=
      (hmean.pow 2).const_mul (1-a)
    filter_upwards [hC, hlhs.eventually_lt hrhs hM2] with c hbc hlt
    exact (sub_lt_sub_iff_left 1).mp (lt_of_mul_lt_mul_right (hbc.trans_lt hlt) (sq_nonneg _))
  · intro a ha
    exact hp.mono fun _ h => h.trans_lt ha

/-! ## The weighted cycle count -/

/-- Each parametrization of a cycle contributes the reciprocal of its length. -/
def cycleWeight (q : ℕ) : ℝ := ((q : ℝ) + 1)⁻¹

/-- The sum of probabilities of cycles of a specified length. -/
def cycleMassSum (n c q : ℕ) : ℝ :=
  ∑ w : CyclePair n c q, uniformMass (cycleEvent w)

/-- The joint-event mass summed over two specified lengths. -/
def cycleJointMassSum (n c q r : ℕ) : ℝ :=
  ∑ w : CyclePair n c q, ∑ z : CyclePair n c r,
    uniformMass (fun T => cycleEvent w T ∧ cycleEvent z T)

/-- The mean weighted count of cycles at most the truncation length. -/
def cycleTruncatedMean (n c K : ℕ) : ℝ :=
  ∑ q : Fin K, cycleWeight q.val * cycleMassSum n c q.val

/-- The number of embeddings times the common event probability gives the first moment. -/
theorem cycleMassSum_eq (n c q : ℕ) (hc : 0 < c) :
    cycleMassSum n c q = (n.descFactorial (q+1) : ℝ) *
      (c.descFactorial (q+1) : ℝ) * ((c : ℝ)^3)⁻¹ ^ (q+1) := by
  classical
  unfold cycleMassSum
  simp only [cycleEvent_mass hc, sum_const, card_univ, nsmul_eq_mul,
    Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fin, Nat.cast_mul]

/-- For the density-scaled sample size, the weighted mean is the falling-factorial sum. -/
theorem cycleTruncatedMean_eq_cycleMean (l : ℝ) (K c : ℕ) (hc : 0 < c) :
    cycleTruncatedMean ⌊l * (c : ℝ)^2⌋₊ c K = cycleMean l K c := by
  unfold cycleTruncatedMean cycleMean
  rw [sum_fin_eq_sum_range]
  apply sum_congr rfl
  intro q hq
  rw [dif_pos (mem_range.mp hq)]
  change cycleWeight q * cycleMassSum _ c q = _
  rw [cycleMassSum_eq _ _ _ hc]
  simp only [cycleWeight, inv_pow, ← pow_mul, div_eq_mul_inv, mul_inv]
  ring

/-- The product part of the weighted second moment is the square of the mean. -/
lemma cycle_weighted_product_sum (n c K : ℕ) :
    (∑ q : Fin K, ∑ r : Fin K, cycleWeight q.val * cycleWeight r.val *
      (cycleMassSum n c q.val * cycleMassSum n c r.val)) =
      cycleTruncatedMean n c K ^ 2 := by
  unfold cycleTruncatedMean
  rw [pow_two, sum_mul]
  apply sum_congr rfl
  intro q _
  rw [mul_sum]
  apply sum_congr rfl
  intro r _
  ring

/-- Rotation corrections occur only at equal lengths and sum to the mean. -/
lemma cycle_weighted_diagonal_sum (n c K : ℕ) :
    (∑ q : Fin K, ∑ r : Fin K, cycleWeight q.val * cycleWeight r.val *
      (if q.val = r.val then (q.val+1 : ℝ) * cycleMassSum n c q.val else 0)) =
      cycleTruncatedMean n c K := by
  classical
  unfold cycleTruncatedMean
  apply sum_congr rfl
  intro q _
  calc
    _ = ∑ r : Fin K, if q = r then cycleWeight q.val * cycleMassSum n c q.val else 0 := by
      apply sum_congr rfl
      intro r _
      by_cases h : q = r
      · subst r
        have hq : (q.val : ℝ) + 1 ≠ 0 := by positivity
        simp [cycleWeight]
        field_simp
      · have hval : q.val ≠ r.val := fun he => h (Fin.ext he)
        simp only [if_neg h, if_neg hval, mul_zero]
    _ = _ := by simp

/-- A second-moment estimate for every pair of lengths bounds the variance of
the entire weighted cycle count. -/
theorem cycleTruncatedMean_secondMoment_bound {n c K : ℕ} (hc : 0 < c)
    (C : Fin K → Fin K → ℝ)
    (h : ∀ q r : Fin K, cycleJointMassSum n c q.val r.val ≤
      cycleMassSum n c q.val * cycleMassSum n c r.val +
        (if q.val = r.val then (q.val+1 : ℝ) * cycleMassSum n c q.val else 0) +
        C q r / (c : ℝ)) :
    (1 - tileProb c n) * cycleTruncatedMean n c K ^ 2 ≤
      cycleTruncatedMean n c K +
        (∑ q : Fin K, ∑ r : Fin K, cycleWeight q.val * cycleWeight r.val * C q r) /
          (c : ℝ) := by
  classical
  let I := Σ q : Fin K, CyclePair n c q.val
  let P (i : I) (T : Fin n → Fin 4 → Fin c) : Prop := cycleEvent i.2 T
  let w (i : I) : ℝ := cycleWeight i.1.val
  let _ : Nonempty (Fin n → Fin 4 → Fin c) := ⟨fun _ _ => ⟨0, hc⟩⟩
  have hm : (∑ i : I, w i * uniformMass (P i)) = cycleTruncatedMean n c K := by
    dsimp only [I, P, w]
    rw [Fintype.sum_sigma]
    simp only [cycleTruncatedMean, cycleMassSum, mul_sum]
  have hq : (∑ i : I, ∑ j : I, w i * w j * uniformMass (fun T => P i T ∧ P j T)) =
      ∑ q : Fin K, ∑ r : Fin K, cycleWeight q.val * cycleWeight r.val *
        cycleJointMassSum n c q.val r.val := by
    dsimp only [I, P, w]
    simp_rw [Fintype.sum_sigma]
    apply sum_congr rfl
    intro q _
    rw [sum_comm]
    simp only [cycleJointMassSum, mul_sum]
  have hvar := mass_complement_mul_mean_sq_le (@Tiles c n) P w
    (fun i T hi => cycleEvent_tiles i.2 T hi)
  rw [hm, hq, ← tileProb_eq_mass] at hvar
  have hw (q : Fin K) : 0 ≤ cycleWeight q.val := by
    unfold cycleWeight
    positivity
  have hweighted :
      (∑ q : Fin K, ∑ r : Fin K, cycleWeight q.val * cycleWeight r.val *
        cycleJointMassSum n c q.val r.val) ≤
      ∑ q : Fin K, ∑ r : Fin K, cycleWeight q.val * cycleWeight r.val *
        (cycleMassSum n c q.val * cycleMassSum n c r.val +
          (if q.val = r.val then (q.val+1 : ℝ) * cycleMassSum n c q.val else 0) +
          C q r / (c : ℝ)) := by
    apply sum_le_sum
    intro q _
    apply sum_le_sum
    intro r _
    exact mul_le_mul_of_nonneg_left (h q r) (mul_nonneg (hw q) (hw r))
  have herr :
      (∑ q : Fin K, ∑ r : Fin K, cycleWeight q.val * cycleWeight r.val * (C q r / (c:ℝ))) =
      (∑ q : Fin K, ∑ r : Fin K, cycleWeight q.val * cycleWeight r.val * C q r) / (c:ℝ) := by
    simp only [div_eq_mul_inv, sum_mul, mul_assoc]
  simp only [mul_add, sum_add_distrib, cycle_weighted_product_sum, cycle_weighted_diagonal_sum,
    herr] at hweighted
  linarith only [hvar, hweighted]

/-- For density at least one, a cycle certifies tiling with probability tending to one. -/
theorem tileProb_tendsto_one_of_one_le (l : ℝ) (hl : 1 ≤ l) :
    Filter.Tendsto (fun c : ℕ => tileProb c ⌊l * (c : ℝ) ^ 2⌋₊) Filter.atTop (nhds 1) := by
  classical
  apply tileProb_tendsto_one_of_cycleMean_bound l hl
  · exact Eventually.of_forall (fun c => by
      rw [tileProb_eq_mass]
      exact uniformMass_le_one _)
  · intro K
    have hpairs (q r : Fin K) : ∃ C : ℝ, ∀ᶠ c : ℕ in atTop,
        let n := ⌊l * (c : ℝ)^2⌋₊
        cycleJointMassSum n c q.val r.val ≤
        cycleMassSum n c q.val * cycleMassSum n c r.val +
          (if q.val = r.val then (q.val+1 : ℝ) * cycleMassSum n c q.val else 0) + C / (c : ℝ) :=
      cycle_pair_secondMoment_le hl q.val r.val
    choose C hC using hpairs
    refine ⟨∑ q : Fin K, ∑ r : Fin K, cycleWeight q.val * cycleWeight r.val * C q r, ?_⟩
    have hall := eventually_all.2 (fun q : Fin K => eventually_all.2 (fun r : Fin K => hC q r))
    filter_upwards [eventually_gt_atTop (0 : ℕ), hall] with c hc h
    have hb := cycleTruncatedMean_secondMoment_bound hc C h
    rw [cycleTruncatedMean_eq_cycleMean l K c hc] at hb
    exact hb

end

end OpenProblems.QEDE018

theorem solution (l : ℝ) (hl : 1 ≤ l) :
    Filter.Tendsto (fun c : ℕ => OpenProblems.QEDE018.tileProb c ⌊l * (c : ℝ) ^ 2⌋₊)
      Filter.atTop (nhds 1) :=
  OpenProblems.QEDE018.tileProb_tendsto_one_of_one_le l hl
