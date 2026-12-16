-- Prove2me | solution 1 for XYSort.RAM.Endpt.main_of_indexed
-- status  : ACCEPTED   (prove)
-- author  : @orz
-- created : 2026-12-16T09:51:55.793166+00:00
-- url     : https://prove2.me/submissions/3344b489-012c-46cd-b47a-34710dc2ce39

import Definitions.hex_5f.hex_c9.Def_XYSortInterfaces
import Theorems.hex_50.hex_95.Thm_XYSort_RAM_main_of_probes

-- Solutions.ComparisonTail
section
namespace XYSort
open Finset
variable {s : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
private theorem divsum {α : Type} (s : Finset α) (f : α → ℝ) (y : ℝ) : (∑ a ∈ s, f a) / y = ∑ a ∈ s, f a / y := by simp_rw [div_eq_mul_inv, sum_mul]

private theorem single_moment (p : Ω → Prop) [DecidablePred p] :
    (∑ w, Real.exp (-(if p w then 1 else 0 : ℝ))) ≤
    Real.exp (-(((univ.filter p).card : ℝ) / Fintype.card Ω) / 2) * Fintype.card Ω := by
  have h1 : Real.exp (-1) ≤ (1:ℝ)/2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith [Real.add_one_le_exp 1]
  have hc : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  calc
    _ ≤ ∑ w, (1 - (if p w then 1 else 0 : ℝ) / 2) := by
      apply sum_le_sum
      intro w _
      split
      · linarith
      · simp
    _ = (-(((univ.filter p).card : ℝ) / Fintype.card Ω) / 2 + 1) * Fintype.card Ω := by
      rw [sum_sub_distrib, ← divsum, sum_boole, sum_const, card_univ, nsmul_eq_mul]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hc.le

theorem comparison_tail (bad : Fin s → Ω → Prop) [∀ i, DecidablePred (bad i)]
    (k : ℕ) (μ : ℝ)
    (hμ : μ ≤ ∑ i, ((univ.filter (bad i)).card : ℝ) / Fintype.card Ω) :
    ((univ.filter (fun x : Fin s → Ω => (univ.filter (fun i => bad i (x i))).card ≤ k)).card : ℝ) ≤
      Real.exp ((k:ℝ) - μ/2) * (Fintype.card (Fin s → Ω) : ℝ) := by
  let S := fun x : Fin s → Ω => (univ.filter (fun i => bad i (x i))).card
  let B := univ.filter (fun x : Fin s → Ω => S x ≤ k)
  let f := fun i w => Real.exp (-(if bad i w then 1 else 0 : ℝ))
  let q := fun i => ((univ.filter (bad i)).card : ℝ) / Fintype.card Ω
  have point (x : Fin s → Ω) : Real.exp (-(S x : ℝ)) = ∏ i, f i (x i) := by
    unfold S f
    rw [← Real.exp_sum, sum_neg_distrib, sum_boole]
  have lim : (∑ x : Fin s → Ω, Real.exp (-(S x : ℝ))) ≤
      Real.exp (-(μ / 2)) * (Fintype.card (Fin s → Ω) : ℝ) := by
    simp_rw [point]
    rw [← Fintype.prod_sum (κ := fun _ : Fin s => Ω) f]
    calc
      _ ≤ ∏ i, (Real.exp (-(q i) / 2) * Fintype.card Ω) := by
        refine prod_le_prod (fun i _ => sum_nonneg fun w _ => (Real.exp_pos _).le) ?_
        exact fun i _ => single_moment (bad i)
      _ = Real.exp (-(∑ i, q i) / 2) * (Fintype.card (Fin s → Ω) : ℝ) := by
        rw [prod_mul_distrib, ← Real.exp_sum, ← divsum, sum_neg_distrib,
          prod_const, card_univ, Fintype.card_fun, Nat.cast_pow]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        apply Real.exp_le_exp.mpr
        change μ ≤ ∑ i, q i at hμ
        linarith
  calc
    (B.card : ℝ) = ∑ _x ∈ B, (1:ℝ) := by simp
    _ ≤ ∑ x ∈ B, Real.exp k * Real.exp (-(S x : ℝ)) := by
      apply sum_le_sum
      intro x hx
      rw [← Real.exp_add, Real.one_le_exp_iff]
      exact sub_nonneg.mpr (Nat.cast_le.mpr (mem_filter.mp hx).2)
    _ ≤ ∑ x : Fin s → Ω, Real.exp k * Real.exp (-(S x : ℝ)) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun _ _ _ => by positivity)
    _ ≤ _ := by
      rw [← mul_sum, sub_eq_add_neg, Real.exp_add, mul_assoc]
      exact mul_le_mul_of_nonneg_left lim (Real.exp_pos _).le

end XYSort
end

-- Solutions.OrderParameters
section
namespace XYSort
open Filter
theorem eventually_polylog (C j : ℕ) (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop, C * (ell n)^j ≤ n := by
  have lim := tendsto_pow_const_div_const_pow_of_one_lt j (show (1:ℝ) < 2 by norm_num)
  obtain ⟨k,hk⟩ := eventually_atTop.mp (lim.eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < 1/(4*(C:ℝ)))))
  filter_upwards [eventually_ge_atTop (2^k)] with n hn
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  have he : k ≤ ell n := by
    rw [← Nat.clog_pow 2 k (by decide)]
    exact Nat.clog_mono_right 2 (by omega)
  have h := hk (ell n) he
  change (ell n:ℝ)^j / (2:ℝ)^(ell n) < 1/(4*(C:ℝ)) at h
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at h
  have hh : (ell n)^j * (4*C) < 2^(ell n) := by exact_mod_cast h
  have ht : 1 < 2*n := by omega
  have hpow : 2^(ell n) < 2*n*2 := by
    have h0 : 0 < ell n := Nat.clog_pos (by decide) ht
    have q : ell n = (ell n).pred+1 := (Nat.succ_pred_eq_of_pos h0).symm
    rw [q,pow_succ]
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_pred_clog_lt_self (by decide) ht) (by decide)
  have eq : (ell n)^j * (4*C) = 4 * (C * (ell n)^j) := by ring
  omega

end XYSort
end

-- Solutions.Claim32
section
namespace XYSort
open Finset Filter
theorem parameter_bounds {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ ell n ∧ 2 ≤ sampleDenom n ∧ scales n ≤ 2*ell n ∧ Real.log n ≤ (ell n:ℝ) := by
  have he : 2 ≤ ell n := by
    change 1 < Nat.clog 2 (2*n)
    rw [Nat.lt_clog_iff_pow_lt (by decide)]
    omega
  have hd : 2 ≤ sampleDenom n := by
    have hl := Nat.pow_le_pow_left he 2
    exact le_trans (by decide : 2 ≤ ((2:ℕ)^2)^4) (Nat.pow_le_pow_left hl 4)
  have ht : 2*n ≤ 2^ell n := Nat.le_pow_clog (by decide) _
  refine ⟨he,hd,?_,?_⟩
  · apply Nat.clog_le_of_le_pow
    rw [mul_comm 2, pow_mul]
    have hl : sampleLength n ≤ n^2+1 := Nat.div_le_self _ _
    exact hl.trans ((show n^2+1 ≤ (2*n)^2 by nlinarith).trans (Nat.pow_le_pow_left ht _))
  · have h : (n:ℝ) ≤ (2:ℝ)^ell n := by exact_mod_cast (show n ≤ 2^ell n by omega)
    have hp : 0 < n := by omega
    apply (Real.log_le_log (by positivity) h).trans
    rw [Real.log_pow]
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
    exact mul_le_of_le_one_right (by positivity) h2

end XYSort
end

-- Solutions.TapePrefix
section
namespace XYSort
open Finset
/-- Each accepted prefix can be followed by any suffix. -/
theorem tapePrefix_card {B m k : ℕ} (h : m ≤ m+k) (A : Finset (Fin m → Fin B)) :
    (univ.filter fun w => tapePrefix (B := B) h w ∈ A).card =
      A.card * Fintype.card (Fin k → Fin B) := by
  rw [← card_univ,← card_product]
  apply card_equiv (Fin.appendEquiv m k).symm
  intro w
  simp only [mem_filter,mem_univ,true_and,mem_product,and_true]
  rfl

/-- A uniform random tape of length t restricts to a uniform tape of
every smaller length. The event need only depend on the prefix. -/
theorem prefix_fraction {B m t : ℕ} (hb : 0 < B) (h : m ≤ t)
    (A : Finset (Fin m → Fin B)) :
    ((univ.filter fun w => tapePrefix (B := B) h w ∈ A).card : ℝ) /
      Fintype.card (Fin t → Fin B) = (A.card : ℝ) / Fintype.card (Fin m → Fin B) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have : Nonempty (Fin k → Fin B) := ⟨fun _ => ⟨0,hb⟩⟩
  have pos : 0 < (Fintype.card (Fin k → Fin B) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [tapePrefix_card h A, Fintype.card_congr (Fin.appendEquiv (α := Fin B) m k).symm,
    Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ pos.ne']

/-- Reading any distinct slots of a uniform tape gives the same distribution
as a fresh tape of the corresponding length, even for nonconsecutive slots. -/
theorem slots_fraction {B m t : ℕ} (hb : 0 < B) (slots : Fin m → Fin t)
    (hi : Function.Injective slots) (A : Finset (Fin m → Fin B)) :
    ((univ.filter fun w : Fin t → Fin B => (w ∘ slots) ∈ A).card : ℝ) /
      Fintype.card (Fin t → Fin B) = (A.card : ℝ) / Fintype.card (Fin m → Fin B) := by
  have h : m ≤ t := by simpa using Fintype.card_le_of_injective slots hi
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE h) slots
    (Fin.castLEEmb h).injective hi
  have same : (univ.filter fun w : Fin t → Fin B => (w ∘ slots) ∈ A).card =
      (univ.filter fun w => tapePrefix (B := B) h w ∈ A).card := by
    let e : Equiv.Perm (Fin t → Fin B) := Equiv.arrowCongr σ.symm (Equiv.refl _)
    apply card_equiv e
    intro w
    have spec : tapePrefix h (e w) = w ∘ slots := by
      funext i
      change w (σ (Fin.castLE h i)) = w (slots i)
      rw [hσ]
    simp only [mem_filter,mem_univ,spec]
  rw [same]
  exact prefix_fraction hb h A

end XYSort
end

-- Solutions.RadixSize
section
namespace XYSort
variable (P : Program) {n m k : ℕ}
/-- One more bit than the floor logarithm strictly dominates the input
size. Repeating that group of bits gives the program's radix. -/
theorem radix_lower (n : ℕ) : (n+1)^(P.factor+1) < radix P n := by
  rw [radix,Nat.mul_comm (P.factor+1),Nat.pow_mul]
  exact Nat.pow_lt_pow_left (Nat.lt_pow_of_log_lt (by decide) (Nat.lt_succ_self _))
    (Nat.succ_ne_zero _)

theorem radix_power_lt (n : ℕ) {a : ℕ} (ha : a ≤ P.factor + 1) :
    n^a < radix P n := by
  exact (Nat.pow_le_pow_left (Nat.le_succ n) a).trans_lt
    ((Nat.pow_le_pow_right (Nat.succ_pos _) ha).trans_lt (radix_lower P n))

end XYSort
end

-- Solutions.DecodeWord
section
namespace XYSort.RAM
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
noncomputable def calculate (tape : ℕ → Fin (radix P n)) (s : Data) : List Prim → Data
  | [] => s
  | p :: ps => calculate (dropTape tape 1) (p.eval P X Y s (tape 0)) ps

theorem straight_exec (ps : List Prim) (tape : ℕ → Fin (radix P n)) (s : Data) :
    Exec P X Y tape (straight ps) s ps.length (calculate P X Y tape s ps) := by
  induction ps generalizing s tape with
  | nil => exact .skip
  | cons p ps ih =>
    rw [List.length_cons,Nat.add_comm]
    exact .seq (.prim p) (ih _ _)

end XYSort.RAM
end

-- Solutions.PrefixScale
section
namespace XYSort
theorem prefixBits_shorten {D r t a b : ℕ} (hrt : r ≤ t) (ht : t ≤ D)
    (eq : prefixBits D t a = prefixBits D t b) : prefixBits D r a = prefixBits D r b := by
  unfold prefixBits at *
  rw [show D-r = (D-t)+(t-r) by omega,Nat.pow_add,← Nat.div_div_eq_div_mul,
    ← Nat.div_div_eq_div_mul,eq]

theorem lcp_le (D a b : ℕ) : lcp D a b ≤ D := Nat.findGreatest_le D

theorem lcp_eq {D a b : ℕ} (ha : a < 2^D) (hb : b < 2^D) :
    prefixBits D (lcp D a b) a = prefixBits D (lcp D a b) b := by
  apply Nat.findGreatest_spec (P := fun t => prefixBits D t a = prefixBits D t b) (Nat.zero_le D)
  simp [prefixBits,Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hb]

theorem le_lcp {D t a b : ℕ} (ht : t ≤ D) (eq : prefixBits D t a = prefixBits D t b) :
    t ≤ lcp D a b :=
  Nat.le_findGreatest (P := fun t => prefixBits D t a = prefixBits D t b) ht eq

theorem shifted_fits {d a : ℕ} (ha : a < 2^d) : a + thirdShift (d+3) < 2^(d+3) := by
  unfold thirdShift
  rw [Nat.pow_add]
  omega

end XYSort
end

-- Solutions.DyadicSplit
section
namespace XYSort
open Finset
variable {j k l m x : ℕ}
/-- Intersecting dyadic intervals are nested, with the smaller exponent
determining the contained interval. -/
theorem dyadic_nested (h : j ≤ l) (hx : x ∈ dyadicI j k) (hy : x ∈ dyadicI l m) :
    dyadicI j k ⊆ dyadicI l m := by
  have he (a : ℕ) : a * 2^l = (a * 2^(l-j)) * 2^j := by
    rw [Nat.mul_assoc,← pow_add,Nat.sub_add_cancel h]
  obtain ⟨hl,hr⟩ := mem_Ico.mp hx
  obtain ⟨hl',hr'⟩ := mem_Ico.mp hy
  rw [he] at hl' hr'
  have low : m * 2^(l-j) ≤ k := by
    by_contra! hk
    exact hr.not_ge ((Nat.mul_le_mul_right _ hk).trans hl')
  have high : k+1 ≤ (m+1) * 2^(l-j) := by
    by_contra! hk
    exact hr'.not_ge ((Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hk)).trans hl)
  intro y hy
  obtain ⟨h1,h2⟩ := mem_Ico.mp hy
  rw [dyadicI, mem_Ico, he m, he (m+1)]
  exact ⟨(Nat.mul_le_mul_right _ low).trans h1,h2.trans_le (Nat.mul_le_mul_right _ high)⟩

theorem dyadic_nested_or (hx : x ∈ dyadicI j k) (hy : x ∈ dyadicI l m) :
    dyadicI j k ⊆ dyadicI l m ∨ dyadicI l m ⊆ dyadicI j k := by
  rcases le_total j l with h | h
  · exact Or.inl (dyadic_nested h hx hy)
  · exact Or.inr (dyadic_nested h hy hx)

end XYSort
end

-- Solutions.TriePieces
section
namespace XYSort.Trie
open Finset
def Starts (T : Pieces) (x : ℕ) := ∃ j k, (j,k) ∈ T ∧ k*2^j = x

def Ends (T : Pieces) (x : ℕ) := ∃ j k, (j,k) ∈ T ∧ (k+1)*2^j = x+1

/-- Pieces partitioning the depths of one path. -/
structure Partition (D : ℕ) (T : Pieces) : Prop where
  bounded : ∀ j k, (j,k) ∈ T → (k+1)*2^j ≤ D+1
  cover : ∀ x ≤ D, ∃ j k, (j,k) ∈ T ∧ x ∈ dyadicI j k
  unique : ∀ j k l m, (j,k) ∈ T → (l,m) ∈ T →
    ∀ x ∈ dyadicI j k, x ∈ dyadicI l m → (j,k) = (l,m)

variable {D j k l m x : ℕ} {T : Pieces}
theorem left_mem (j k : ℕ) : k*2^j ∈ dyadicI j k := by
  exact mem_Ico.mpr ⟨le_rfl,Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.two_pow_pos _)⟩

theorem mem_iff_div : x ∈ dyadicI j k ↔ x / 2^j = k := by
  constructor
  · intro h
    exact Nat.div_eq_of_lt_le (mem_Ico.mp h).1 (mem_Ico.mp h).2
  · rintro rfl
    exact mem_Ico.mpr ⟨Nat.div_mul_le_self _ _,
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mp (Nat.lt_succ_self _)⟩

/-- If the start of any stored piece belongs to I, I's first depth is
also stored. A lookup failure there therefore rules out the whole of I. -/
theorem Partition.start_of_start (p : Partition D T) (hx : x ∈ dyadicI j k)
    (hs : Starts T x) : Starts T (k*2^j) := by
  obtain ⟨r,s,hr,rfl⟩ := hs
  have hu : k*2^j ≤ s*2^r := (mem_Ico.mp hx).1
  have hd := p.bounded r s hr
  have hlt := (mem_Ico.mp (left_mem r s)).2
  obtain ⟨l,m,hl,ha⟩ := p.cover _ (show k*2^j ≤ D by omega)
  refine ⟨l,m,hl,?_⟩
  apply le_antisymm (mem_Ico.mp ha).1
  rcases dyadic_nested_or ha (left_mem j k) with h|h
  · exact (mem_Ico.mp (h (left_mem l m))).1
  · have eq := p.unique l m r s hl hr _ (h hx) (left_mem r s)
    cases eq
    exact hu

/-- If a node ends inside I, a continuing path must start a fresh piece
at the depth just beyond I. A piece crossing the boundary would contain
the node's own depth, contradicting uniqueness. -/
theorem Partition.start_after_end (p : Partition D T) (hx : x ∈ dyadicI j k)
    (he : Ends T x) (hle : (k+1)*2^j ≤ D) : Starts T ((k+1)*2^j) := by
  obtain ⟨r,s,hr,hend⟩ := he
  obtain ⟨l,m,hl,hb⟩ := p.cover _ hle
  refine ⟨l,m,hl,?_⟩
  obtain ⟨low,high⟩ := mem_Ico.mp hb
  apply le_antisymm low
  by_contra! hlt
  have hy : m*2^l ∈ dyadicI j k ∨ k*2^j ∈ dyadicI l m := by
    simp only [dyadicI,mem_Ico]
    have := (mem_Ico.mp (left_mem j k)).2
    omega
  have nested : dyadicI l m ⊆ dyadicI j k ∨ dyadicI j k ⊆ dyadicI l m := by
    rcases hy with h|h
    · exact dyadic_nested_or (left_mem l m) h
    · exact dyadic_nested_or h (left_mem j k)
  rcases nested with h|h
  · exact lt_irrefl _ (mem_Ico.mp (h hb)).2
  · have hnode : x ∈ dyadicI r s := by
      have := (mem_Ico.mp (left_mem r s)).2
      rw [dyadicI,mem_Ico]
      omega
    have eq := p.unique l m r s hl hr _ (h hx) hnode
    cases eq
    have := (mem_Ico.mp hx).2
    omega

theorem candidates_card (D : ℕ) (depths : Finset ℕ) :
    (candidates D depths).card ≤ depths.card * (height D + 1) := by
  apply card_image_le.trans
  rw [card_product,card_range]

variable {depths : Finset ℕ}
theorem height_bound (h : (k+1)*2^j ≤ D+1) : j ≤ height D := by
  have he : 2^j ≤ (k+1)*2^j := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (he.trans (h.trans (Nat.le_pow_clog (by decide) _)))

end XYSort.Trie
end

-- Solutions.TrieEdges
section
namespace XYSort.Trie
open Finset
variable {lo hi x j k l m : ℕ}
theorem edge_cover (ha : lo ≤ x) (hb : x ≤ hi) :
    ∃ j k, (j,k) ∈ edge lo hi ∧ x ∈ dyadicI j k := by
  refine ⟨largest lo hi x, x / 2^(largest lo hi x),?_,mem_iff_div.mpr rfl⟩
  exact mem_image.mpr ⟨x,mem_Icc.mpr ⟨ha,hb⟩,rfl⟩

theorem edge_bounds (hp : (j,k) ∈ edge lo hi) :
    lo ≤ k*2^j ∧ (k+1)*2^j ≤ hi+1 := by
  obtain ⟨x,hx,he⟩ := mem_image.mp hp
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  obtain ⟨hl,hr⟩ := mem_Icc.mp hx
  have h0 : Fits lo hi x 0 := by simp [Fits,hl,hr]
  exact Nat.findGreatest_spec (Nat.zero_le (height hi)) h0

/-- A strictly larger dyadic interval containing this piece cannot fit. -/
theorem edge_maximal (hp : (j,k) ∈ edge lo hi)
    (sub : dyadicI j k ⊆ dyadicI l m)
    (hl : lo ≤ m*2^l) (hr : (m+1)*2^l ≤ hi+1) : l ≤ j := by
  obtain ⟨x,hx,he⟩ := mem_image.mp hp
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  have hm := mem_iff_div.mp (sub (mem_iff_div.mpr (rfl : x / 2^(largest lo hi x) = _)))
  have hf : Fits lo hi x l := by unfold Fits; rw [hm]; exact ⟨hl,hr⟩
  exact Nat.le_findGreatest (height_bound hr) hf

theorem edge_unique (hp : (j,k) ∈ edge lo hi) (hq : (l,m) ∈ edge lo hi)
    (hx : x ∈ dyadicI j k) (hy : x ∈ dyadicI l m) : (j,k) = (l,m) := by
  have eq : j = l := by
    rcases le_total j l with h|h
    · exact le_antisymm h (edge_maximal hp (dyadic_nested h hx hy)
        (edge_bounds hq).1 (edge_bounds hq).2)
    · exact le_antisymm (edge_maximal hq (dyadic_nested h hy hx)
        (edge_bounds hp).1 (edge_bounds hp).2) h
  subst l
  exact Prod.ext rfl ((mem_iff_div.mp hx).symm.trans (mem_iff_div.mp hy))

/-- Either the parent sticks out to the left, or it sticks out to the right.
This forces the corresponding extremal block number at the given height. -/
theorem edge_extreme (hp : (j,k) ∈ edge lo hi) :
    k = (lo-1) / 2^j + 1 ∨ k = (hi+1) / 2^j - 1 := by
  obtain ⟨hl,hr⟩ := edge_bounds hp
  have hk := Nat.mod_add_div k 2
  rcases Nat.mod_two_eq_zero_or_one k with h|h
  · have hleft : (k/2)*2^(j+1) = k*2^j := by
      rw [show k/2 * 2^(j+1) = (2*(k/2)) * 2^j by ring, show 2*(k/2) = k by omega]
    have hright : (k/2+1)*2^(j+1) = (k+2)*2^j := by
      rw [show (k/2+1)*2^(j+1) = (2*(k/2)+2) * 2^j by ring,show 2*(k/2)+2 = k+2 by omega]
    have he : hi+1 < (k+2)*2^j := by
      by_contra! hfit
      have sub : dyadicI j k ⊆ dyadicI (j+1) (k/2) := by
        intro y hy
        rw [dyadicI,mem_Ico,hleft,hright]
        exact ⟨(mem_Ico.mp hy).1,lt_of_lt_of_le (mem_Ico.mp hy).2
          (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩
      exact (Nat.lt_succ_self j).not_ge (edge_maximal hp sub (hl.trans_eq hleft.symm)
        (hright.trans_le hfit))
    right
    rw [Nat.div_eq_of_lt_le hr he,Nat.add_sub_cancel]
  · have hodd : 0 < k := by omega
    have hleft : (k/2)*2^(j+1) = (k-1)*2^j := by
      rw [show k/2 * 2^(j+1) = (2*(k/2)) * 2^j by ring, show 2*(k/2) = k-1 by omega]
    have hright : (k/2+1)*2^(j+1) = (k+1)*2^j := by
      rw [show (k/2+1)*2^(j+1) = (2*(k/2)+2) * 2^j by ring,show 2*(k/2)+2 = k+1 by omega]
    have he : (k-1)*2^j < lo := by
      by_contra! hfit
      have sub : dyadicI j k ⊆ dyadicI (j+1) (k/2) := by
        intro y hy
        rw [dyadicI,mem_Ico,hleft,hright]
        exact ⟨(Nat.mul_le_mul_right _ (Nat.sub_le k 1)).trans (mem_Ico.mp hy).1,
          (mem_Ico.mp hy).2⟩
      exact (Nat.lt_succ_self j).not_ge (edge_maximal hp sub (hfit.trans_eq hleft.symm)
        (hright.trans_le hr))
    left
    have heq : (lo-1) / 2^j = k-1 := by
      apply Nat.div_eq_of_lt_le
      · omega
      · rw [Nat.sub_add_cancel hodd]
        omega
    omega

theorem edge_card (lo hi : ℕ) : (edge lo hi).card ≤ 2 * (height hi + 1) := by
  let J := range (height hi + 1)
  let L := J.image (fun j => (j,(lo-1) / 2^j + 1))
  let R := J.image (fun j => (j,(hi+1) / 2^j - 1))
  have sub : edge lo hi ⊆ L ∪ R := by
    rintro ⟨j,k⟩ hp
    have hj : j ∈ J := mem_range.mpr (Nat.lt_succ_of_le (height_bound (edge_bounds hp).2))
    rcases edge_extreme hp with e|e
    · exact mem_union_left _ (mem_image.mpr ⟨j,hj,Prod.ext rfl e.symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨j,hj,Prod.ext rfl e.symm⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  rw [two_mul,← card_range (height hi+1)]
  exact Nat.add_le_add card_image_le card_image_le

end XYSort.Trie
end

-- Solutions.Depths
section
namespace XYSort
open Finset
theorem depths_card (D : ℕ) (H : Finset ℕ) : (depths D H).card ≤ 3*H.card := by
  apply card_biUnion_le.trans
  apply (sum_le_sum (g := fun _ => 3) (fun _ _ => card_le_three)).trans
  simp [mul_comm]

end XYSort
end

-- Solutions.TriePaths
section
namespace XYSort.Trie
open Finset
variable {x j k : ℕ}
/-- Three depths are generated per possible scale, each with one left
endpoint per tree height. -/
theorem scale_candidates_card (D : ℕ) (H : Finset ℕ) :
    (candidates D (depths D H)).card ≤ 3 * H.card * (height D + 1) :=
  (candidates_card _ _).trans (Nat.mul_le_mul_right _ (depths_card D H))

end XYSort.Trie
end

-- Solutions.TrieShrink
section
namespace XYSort
open Finset
variable {j k : ℕ}
/-- On a miss discard the whole interval. On a match extending beyond
its end retain only later candidates. Otherwise keep the interval itself. -/
theorem dyadic_shrink {Q : Finset ℕ}
    (hl : Q.card ≤ 3*(Q ∩ dyadicI j k).card)
    (hu : 3*(Q ∩ dyadicI j k).card ≤ 2*Q.card) :
    3*(Q \ dyadicI j k).card ≤ 2*Q.card ∧
    3*(Q.filter fun x => (k+1)*2^j ≤ x).card ≤ 2*Q.card ∧
    3*(Q ∩ dyadicI j k).card ≤ 2*Q.card := by
  have hmiss : 3*(Q \ dyadicI j k).card ≤ 2*Q.card := by
    have := card_sdiff_add_card_inter Q (dyadicI j k)
    omega
  refine ⟨hmiss,(Nat.mul_le_mul_left _ (card_le_card ?_)).trans hmiss,hu⟩
  intro x hx
  obtain ⟨hx,hle⟩ := mem_filter.mp hx
  exact mem_sdiff.mpr ⟨hx,fun he => (mem_Ico.mp he).2.not_ge hle⟩

/-- Two successive reductions by a factor of 2/3 more than halve the count.
The reduction hypothesis is needed only before the first singleton or empty set. -/
theorem dyadic_iterations (m : ℕ → ℕ)
    (hstep : ∀ t < 2*Nat.clog 2 (m 0), 1 < m t → 3*m (t+1) ≤ 2*m t) :
    ∃ t ≤ 2*Nat.clog 2 (m 0), m t ≤ 1 := by
  let b := Nat.clog 2 (m 0)
  by_contra! bad
  have halve (t : ℕ) (ht : t < b) : 2 * m (2*(t+1)) ≤ m (2*t) := by
    have h1 : 2*t < 2*b := by omega
    have h2 : 2*t+1 < 2*b := by omega
    have s1 := hstep _ h1 (bad _ h1.le)
    have s2 := hstep _ h2 (bad _ h2.le)
    rw [show 2*(t+1) = 2*t+1+1 by omega]
    omega
  have bound (t : ℕ) (ht : t ≤ b) : 2^t * m (2*t) ≤ m 0 := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ, Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ (halve t ht)).trans (ih (Nat.le_of_succ_le ht))
  have hi : 2^b * m (2*b) ≤ 2^b * 1 := by
    rw [mul_one]
    exact (bound b le_rfl).trans (Nat.le_pow_clog (by decide) _)
  exact (bad (2*b) le_rfl).not_ge (Nat.le_of_mul_le_mul_left hi (Nat.pow_pos (by decide)))

end XYSort
end

-- Solutions.TrieSearch
section
namespace XYSort.Trie
open Finset
/-- Properties used by the search control. A successful answer names the
depth at the end of the edge, not necessarily the queried depth. -/
structure LookupLaws (f : ℕ → Option ℕ) : Prop where
  above : ∀ x y, f x = some y → x ≤ y
  covers : ∀ u y v z, f u = some y → f v = some z → v ≤ y → z ≤ y
  start : ∀ j k x y, x ∈ dyadicI j k → f x = some y → ∃ z, f (k*2^j) = some z
  after : ∀ j k x y z, f (k*2^j) = some y → y < (k+1)*2^j →
    (k+1)*2^j ≤ x → f x = some z → ∃ w, f ((k+1)*2^j) = some w

theorem balanced (Q : Finset ℕ) (hq : 1 < Q.card) :
    let m := (Q ∩ dyadicI (splitLevel Q hq) (splitIndex Q hq)).card
    Q.card ≤ 3*m ∧ 3*m ≤ 2*Q.card :=
  (mem_filter.mp ((anchors Q (splitLevel Q hq)).min'_mem (splitLevel_ok Q hq))).2

variable {f : ℕ → Option ℕ}
private def Actual (f : ℕ → Option ℕ) (y : ℕ) : Prop :=
  y = 0 ∨ ∃ x, f x = some y

private structure Progress (f : ℕ → Option ℕ) (Q : Finset ℕ) (s : SearchState) : Prop where
  cost : s.cost ≤ 2
  shrink : 1 < Q.card → 3*s.remaining.card ≤ 2*Q.card
  finish : Q.card ≤ 1 → s.remaining = ∅
  actual : Actual f s.depth
  preserve : ∀ x ∈ Q, ∀ y, f x = some y → x ∈ s.remaining ∨ y ≤ s.depth

/-- If the returned depth reaches the end of the interval, every key
discarded by jumping to the right is already covered. -/
private theorem jump (hf : LookupLaws f) (Q : Finset ℕ) {stop y key c : ℕ}
    (hq : 1 < Q.card) (hc : c ≤ 2)
    (hshrink : 3*(Q.filter (stop ≤ ·)).card ≤ 2*Q.card)
    (hy : f key = some y) (hstop : stop ≤ y) :
    Progress f Q ⟨Q.filter (stop ≤ ·),y,c⟩ := by
  refine ⟨hc,fun _ => hshrink,fun h => (hq.not_ge h).elim,Or.inr ⟨key,hy⟩,?_⟩
  intro x hx z hz
  rcases le_total stop x with h|h
  · exact Or.inl (mem_filter.mpr ⟨hx,h⟩)
  · exact Or.inr (hf.covers _ _ _ _ hy hz (h.trans hstop))

private theorem interval_progress (hf : LookupLaws f) (Q : Finset ℕ) (hq : 1 < Q.card)
    {j k : ℕ} (lo : Q.card ≤ 3*(Q ∩ dyadicI j k).card)
    (up : 3*(Q ∩ dyadicI j k).card ≤ 2*Q.card) :
    Progress f Q ((intervalProbe Q j k).run f) := by
  obtain ⟨hmiss,hlater,hinside⟩ := dyadic_shrink lo up
  unfold intervalProbe
  cases hleft : f (k*2^j) with
  | none =>
    simp only [Probe.run,hleft]
    refine ⟨by simp,fun _ => hmiss,fun h => (hq.not_ge h).elim,Or.inl rfl,?_⟩
    intro x hx y hy
    refine Or.inl (mem_sdiff.mpr ⟨hx,?_⟩)
    intro hi
    obtain ⟨z,hz⟩ := hf.start _ _ _ _ hi hy
    rw [hleft] at hz
    contradiction
  | some y =>
    simp only [Probe.run,hleft]
    by_cases reach : (k+1)*2^j ≤ y
    · simp only [if_pos reach,Probe.run]
      exact jump hf Q hq (by decide) hlater hleft reach
    simp only [if_neg reach,Probe.run]
    cases hright : f ((k+1)*2^j) with
    | some z =>
      simp only [Probe.run]
      exact jump hf Q hq (by decide) hlater hright (hf.above _ _ hright)
    | none =>
      simp only [Probe.run]
      refine ⟨by simp,fun _ => hinside,fun h => (hq.not_ge h).elim,
        Or.inr ⟨_,hleft⟩,?_⟩
      intro x hx z hz
      rcases le_total (k*2^j) x with h|h
      · refine Or.inl (mem_inter.mpr ⟨hx,mem_Ico.mpr ⟨h,?_⟩⟩)
        by_contra! hlate
        obtain ⟨w,hw⟩ := hf.after _ _ _ _ _ hleft (lt_of_not_ge reach) hlate hz
        rw [hright] at hw
        contradiction
      · exact Or.inr (hf.covers _ _ _ _ hleft hz (h.trans (hf.above _ _ hleft)))

private theorem probe_progress (hf : LookupLaws f) (Q : Finset ℕ) :
    Progress f Q ((probe Q).run f) := by
  unfold probe
  split
  next hq => exact interval_progress hf Q hq (balanced Q hq).1 (balanced Q hq).2
  next hq =>
    split
    next hn =>
      simp only [Probe.run]
      refine ⟨by simp,fun h => (hq h).elim,fun _ => rfl,?_,?_⟩
      · cases hs : f (Q.min' hn) with
        | none => exact Or.inl rfl
        | some y => exact Or.inr ⟨_,hs⟩
      · intro x hx y hy
        have he := card_le_one.mp (le_of_not_gt hq) _ (Q.min'_mem hn) _ hx
        right
        simp [he,hy]
    next hn =>
      refine ⟨by simp [Probe.run],fun h => (hq h).elim,fun _ => rfl,Or.inl rfl,?_⟩
      intro x hx
      exact (hn ⟨x,hx⟩).elim

private structure Invariant (f : ℕ → Option ℕ) (Q : Finset ℕ) (t : ℕ) (s : SearchState) : Prop where
  cost : s.cost ≤ 2*t
  actual : Actual f s.depth
  preserve : ∀ x ∈ Q, ∀ y, f x = some y → x ∈ s.remaining ∨ y ≤ s.depth

private theorem invariant (hf : LookupLaws f) (Q : Finset ℕ) (t : ℕ) :
    Invariant f Q t (rounds f Q t) := by
  induction t with
  | zero => exact ⟨le_rfl,Or.inl rfl,fun _ hx _ _ => Or.inl hx⟩
  | succ t ih =>
    let s := rounds f Q t
    let u := (probe s.remaining).run f
    have hu : Progress f s.remaining u := probe_progress hf _
    rw [rounds]
    refine ⟨?_,?_,?_⟩
    · rw [Nat.mul_succ]
      exact Nat.add_le_add ih.cost hu.cost
    · change Actual f (max s.depth u.depth)
      rcases max_choice s.depth u.depth with h|h
      · rw [h]; exact ih.actual
      · rw [h]; exact hu.actual
    · intro x hx y hy
      rcases ih.preserve _ hx _ hy with hrem|hle
      · exact (hu.preserve _ hrem _ hy).imp_right (fun he => he.trans (le_max_right _ _))
      · exact Or.inr (hle.trans (le_max_left _ _))

private theorem finish (hf : LookupLaws f) (Q : Finset ℕ) :
    (rounds f Q (2*Nat.clog 2 Q.card+1)).remaining = ∅ := by
  let m := fun i => (rounds f Q i).remaining.card
  have hstep (t : ℕ) : 1 < m t → 3*m (t+1) ≤ 2*m t := by
    intro ht
    exact (probe_progress hf (rounds f Q t).remaining).shrink ht
  obtain ⟨t,ht,hle⟩ := dyadic_iterations m (fun t _ => hstep t)
  have stable (i : ℕ) (hi : t ≤ i) : m i ≤ 1 := by
    induction i,hi using Nat.le_induction with
    | base => exact hle
    | succ i _ ih =>
      have hz : (rounds f Q (i+1)).remaining = ∅ :=
        (probe_progress hf (rounds f Q i).remaining).finish ih
      exact (card_eq_zero.mpr hz).le.trans (Nat.zero_le 1)
  exact (probe_progress hf (rounds f Q (2*Nat.clog 2 Q.card)).remaining).finish (stable _ ht)

/-- Every success at a candidate is covered by the actual match returned by
the search, with zero as the initial root depth. -/
theorem search_correct (hf : LookupLaws f) (Q : Finset ℕ) :
    (search f Q).2 ≤ 2*(2*Nat.clog 2 Q.card+1) ∧
    ((search f Q).1 = 0 ∨ ∃ x, f x = some (search f Q).1) ∧
    ∀ x ∈ Q, ∀ y, f x = some y → y ≤ (search f Q).1 := by
  have h := invariant hf Q (2*Nat.clog 2 Q.card+1)
  refine ⟨h.cost,h.actual,?_⟩
  intro x hx y hy
  exact (h.preserve x hx y hy).resolve_left (by rw [finish hf Q]; simp)

end XYSort.Trie
end

-- Solutions.TrieOracle
section
namespace XYSort.Trie
open Finset
open scoped Classical
noncomputable def lookup (S : Finset ℕ) (T : Pieces) (u t : ℕ) : Option ℕ :=
  let R := S.filter (t ≤ ·)
  if h : t ≤ u ∧ Starts T t ∧ R.Nonempty then some (R.min' h.2.2) else none

variable {D u t y : ℕ} {S : Finset ℕ} {T : Pieces}
theorem lookup_eq_some : lookup S T u t = some y ↔
    t ≤ u ∧ Starts T t ∧ y ∈ S ∧ t ≤ y ∧ ∀ z ∈ S, t ≤ z → y ≤ z := by
  unfold lookup
  dsimp only
  split
  · rename_i h
    rw [Option.some.injEq,min'_eq_iff]
    simp only [mem_filter,h.1,h.2.1,true_and,and_assoc, and_imp]
  · rename_i h
    refine ⟨(fun eq => nomatch eq),?_⟩
    rintro ⟨ht,hs,hy,le,_⟩
    exact (h ⟨ht,hs,y,mem_filter.mpr ⟨hy,le⟩⟩).elim

theorem lookup_spec (hd : D ∈ S) (he : ∀ z ∈ S, Ends T z) (hu : u ≤ D) :
    ∀ t ≤ u, Starts T t → ∃ y, lookup S T u t = some y ∧ Ends T y ∧ t ≤ y := by
  intro t ht hs
  let R := S.filter (t ≤ ·)
  have hR : R.Nonempty := ⟨D,mem_filter.mpr ⟨hd,ht.trans hu⟩⟩
  obtain ⟨hmem,hle⟩ := mem_filter.mp (R.min'_mem hR)
  exact ⟨R.min' hR,lookup_eq_some.mpr ⟨ht,hs,hmem,hle,fun z hz hz' =>
    R.min'_le z (mem_filter.mpr ⟨hz,hz'⟩)⟩,he _ hmem,hle⟩

/-- Both non-monotone search rules follow from dyadic partitioning. -/
theorem lookup_laws (p : Partition D T) (hd : D ∈ S) (he : ∀ z ∈ S, Ends T z)
    (hu : u ≤ D) : LookupLaws (lookup S T u) where
  above := fun _ _ h => (lookup_eq_some.mp h).2.2.2.1
  covers := fun _ _ _ _ hy hz le =>
    (lookup_eq_some.mp hz).2.2.2.2 _ (lookup_eq_some.mp hy).2.2.1 le
  start := by
    intro j k x y hx h
    obtain ⟨hxu,hs,_⟩ := lookup_eq_some.mp h
    obtain ⟨z,hz,_⟩ := lookup_spec hd he hu _ ((mem_Ico.mp hx).1.trans hxu)
      (p.start_of_start hx hs)
    exact ⟨z,hz⟩
  after := by
    intro j k x y z ha hy hx hz
    obtain ⟨_,_,hyS,hlo,_⟩ := lookup_eq_some.mp ha
    have bound := hx.trans (lookup_eq_some.mp hz).1
    have start := p.start_after_end (j := j) (k := k) (mem_Ico.mpr ⟨hlo,hy⟩)
      (he y hyS) (bound.trans hu)
    obtain ⟨w,hw,_⟩ := lookup_spec hd he hu _ bound start
    exact ⟨w,hw⟩

end XYSort.Trie
end

-- Solutions.TrieNodes
section
namespace XYSort.Trie
open Finset
/-- Node identifiers are pairs of the depth and the prefix at that depth. -/
def nodeKeys (S : Finset ℕ) (D : ℕ) :=
  S.biUnion fun y => (nodes S D y).image (fun t => (t,prefixBits D t y))

theorem lcp_self (D x : ℕ) : lcp D x x = D :=
  le_antisymm (lcp_le _ _ _) (le_lcp le_rfl rfl)

theorem lcp_symm (D x y : ℕ) : lcp D x y = lcp D y x := by
  simp only [lcp,eq_comm]

variable {D x y z : ℕ} {S : Finset ℕ}
theorem lcp_chain_le (hx : x < 2^D) (hy : y < 2^D) (hz : z < 2^D) :
    min (lcp D x y) (lcp D y z) ≤ lcp D x z := by
  apply le_lcp ((min_le_left _ _).trans (lcp_le _ _ _))
  exact (prefixBits_shorten (min_le_left _ _) (lcp_le _ _ _) (lcp_eq hx hy)).trans
    (prefixBits_shorten (min_le_right _ _) (lcp_le _ _ _) (lcp_eq hy hz))

/-- Replacing x by a closer key preserves the first mismatch with y. -/
theorem lcp_of_lt (hx : x < 2^D) (hy : y < 2^D) (hz : z < 2^D)
    (h : lcp D x y < lcp D x z) : lcp D z y = lcp D x y := by
  have lo := lcp_chain_le hz hx hy
  rw [lcp_symm D z x] at lo
  have hi := lcp_chain_le hx hz hy
  omega

theorem nodeKey_mem {t : ℕ} (hy : y ∈ S) (ht : t ∈ nodes S D y) :
    (t,prefixBits D t y) ∈ nodeKeys S D :=
  mem_biUnion.mpr ⟨y,hy,mem_image_of_mem _ ht⟩

/-- When inserting x, choose an old leaf z maximizing its common prefix
with x. The only possible new keys are x itself and that prefix. Every
shallower branching point of x was already a branching point of z. -/
theorem nodeKeys_insert (small : ∀ y ∈ S, y < 2^D) (hx : x < 2^D) (hz : z ∈ S)
    (best : ∀ y ∈ S, lcp D x y ≤ lcp D x z) :
    nodeKeys (insert x S) D ⊆ insert (D,prefixBits D D x)
      (insert (lcp D x z,prefixBits D (lcp D x z) x) (nodeKeys S D)) := by
  let out := insert (D,prefixBits D D x)
      (insert (lcp D x z,prefixBits D (lcp D x z) x) (nodeKeys S D))
  have old {y t : ℕ} (hy : y ∈ S) (ht : t ∈ nodes S D y) :
      (t,prefixBits D t y) ∈ out :=
    mem_insert_of_mem (mem_insert_of_mem (nodeKey_mem hy ht))
  have common (y : ℕ) (hy : y ∈ S) :
      (lcp D x y,prefixBits D (lcp D x y) x) ∈ out := by
    rcases (best y hy).eq_or_lt with eq|lt
    · rw [eq]
      exact mem_insert_of_mem (mem_insert_self _ _)
    · rw [lcp_eq hx (small y hy)]
      apply old hy
      have he : lcp D y z = lcp D x y :=
        (lcp_symm D y z).trans (lcp_of_lt hx (small _ hy) (small _ hz) lt)
      exact mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨z,hz,he⟩))
  intro key hk
  obtain ⟨y,hy,hk⟩ := mem_biUnion.mp hk
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hk
  change (t,prefixBits D t y) ∈ out
  rcases mem_insert.mp hy with eq|hy
  · subst y
    simp only [nodes,mem_insert,mem_image] at ht
    rcases ht with rfl|rfl|⟨u,rfl|hu,rfl⟩
    · have eq : prefixBits D 0 x = prefixBits D 0 z := by
        simp [prefixBits,Nat.div_eq_of_lt hx,Nat.div_eq_of_lt (small _ hz)]
      rw [eq]
      exact old hz (mem_insert_self _ _)
    · exact mem_insert_self _ _
    · rw [lcp_self]
      exact mem_insert_self _ _
    · exact common _ hu
  · have ht' : t = lcp D y x ∨ t ∈ nodes S D y := by
      simp only [nodes,image_insert,mem_insert] at ht ⊢
      exact ht.elim (fun h => .inr (.inl h)) fun h =>
        h.elim (fun h => .inr (.inr (.inl h))) fun h => h.imp_right fun h => .inr (.inr h)
    rcases ht' with rfl|ht'
    · rw [lcp_symm D y x,← lcp_eq hx (small _ hy)]
      exact common _ hy
    · exact old hy ht'

/-- The compressed trie has at most two keys per sampled integer, plus
the root. A singleton contributes just its root and its leaf. -/
theorem nodeKeys_card (S : Finset ℕ) (D : ℕ) (small : ∀ y ∈ S, y < 2^D) :
    (nodeKeys S D).card ≤ 2*S.card+1 := by
  induction S using Finset.induction_on with
  | empty => simp [nodeKeys]
  | @insert x S hx ih =>
    have sm : ∀ y ∈ S, y < 2^D := fun y hy => small y (mem_insert_of_mem hy)
    rcases S.eq_empty_or_nonempty with rfl|ne
    · simp only [nodeKeys,insert_empty_eq, singleton_biUnion, nodes, image_singleton,
        lcp_self, card_singleton]
      exact card_image_le.trans ((card_insert_le _ _).trans (by simp))
    obtain ⟨z,hz,best⟩ := S.exists_max_image (lcp D x) ne
    have le := card_le_card (nodeKeys_insert sm (small x (mem_insert_self _ _)) hz best)
    have h₁ := le.trans (card_insert_le _ _)
    have h₂ := h₁.trans (Nat.add_le_add_right (card_insert_le _ _) _)
    have prev := ih sm
    rw [card_insert_of_notMem hx]
    omega

end XYSort.Trie
end

-- Solutions.TrieCanonical
section
namespace XYSort.Trie
open Finset
def path (S : Finset ℕ) : Pieces := S.biUnion fun y => edge (low S y) y

variable {S : Finset ℕ} {D t y z j k : ℕ}
theorem low_le (S : Finset ℕ) (y : ℕ) : low S y ≤ y := by
  by_cases hz : y = 0
  · simp [low,hz]
  rw [low,if_neg hz]
  exact (Finset.sup_lt_iff (show (⊥ : ℕ) < y from Nat.pos_of_ne_zero hz)).mpr
    (fun _ hx => (mem_filter.mp hx).2)

/-- All nodes before y are strictly shallower than its incoming edge. -/
theorem before_low (hz : z ∈ S) (hzy : z < y) : z < low S y := by
  rw [low,if_neg (by omega : y ≠ 0)]
  exact Nat.lt_succ_of_le (le_sup (f := id) (mem_filter.mpr ⟨hz,hzy⟩))

theorem low_le_iff (h0 : 0 ∈ S) :
    low S y ≤ t ↔ ∀ z ∈ S, t ≤ z → y ≤ z := by
  constructor
  · intro ht z hz htz
    exact le_of_not_gt fun hzy => (before_low hz hzy).not_ge (ht.trans htz)
  · intro hmin
    by_cases hy : y = 0
    · simp [low,hy]
    have ht : 0 < t := lt_of_not_ge (fun hz => hy (Nat.eq_zero_of_le_zero (hmin 0 h0 hz)))
    rw [low,if_neg hy]
    apply (Finset.sup_lt_iff (show (⊥ : ℕ) < t from ht)).mpr
    intro z hz
    obtain ⟨hs,hl⟩ := mem_filter.mp hz
    exact lt_of_not_ge (fun htz => hl.not_ge (hmin z hs htz))

/-- A piece belongs to the edge of the first node at or beyond each
of its depths, including its start. -/
theorem edge_owner (h0 : 0 ∈ S) (hp : (j,k) ∈ edge (low S y) y)
    (hx : t ∈ dyadicI j k) : t ≤ y ∧ ∀ z ∈ S, t ≤ z → y ≤ z := by
  obtain ⟨a,b⟩ := edge_bounds hp
  obtain ⟨hl,hr⟩ := mem_Ico.mp hx
  exact ⟨Nat.le_of_lt_succ (hr.trans_le b),(low_le_iff h0).mp (a.trans hl)⟩

theorem starts_path (hy : y ∈ S) : Starts (edge (low S y) y) t → Starts (path S) t := by
  rintro ⟨j,k,hp,e⟩
  exact ⟨j,k,mem_biUnion.mpr ⟨y,hy,hp⟩,e⟩

theorem starts_edge_iff (h0 : 0 ∈ S) (hy : y ∈ S) (ht : t ≤ y)
    (hmin : ∀ z ∈ S, t ≤ z → y ≤ z) :
    Starts (edge (low S y) y) t ↔ Starts (path S) t := by
  refine ⟨starts_path hy,?_⟩
  rintro ⟨j,k,hp,rfl⟩
  obtain ⟨z,hz,he⟩ := mem_biUnion.mp hp
  obtain ⟨hl,hm⟩ := edge_owner h0 he (left_mem j k)
  have eq := le_antisymm (hmin z hz hl) (hm y hy ht)
  subst z
  exact ⟨j,k,he,rfl⟩

theorem path_ends (hy : y ∈ S) : Ends (path S) y := by
  obtain ⟨j,k,hp,hx⟩ := edge_cover (low_le S y) le_rfl
  exact ⟨j,k,mem_biUnion.mpr ⟨y,hy,hp⟩,le_antisymm (edge_bounds hp).2 (mem_Ico.mp hx).2⟩

theorem path_root (h0 : 0 ∈ S) : (0,0) ∈ path S := by
  obtain ⟨j,k,hp,hx⟩ := edge_cover (low_le S 0) le_rfl
  have hj := height_bound (edge_bounds hp).2
  have hk := mem_iff_div.mp hx
  simp [height] at hj hk
  subst j k
  exact mem_biUnion.mpr ⟨0,h0,hp⟩

theorem path_spec (S : Finset ℕ) (h0 : 0 ∈ S) (hd : D ∈ S) (hb : ∀ x ∈ S, x ≤ D) :
    Partition D (path S) ∧ (0,0) ∈ path S ∧ (∀ x ∈ S, Ends (path S) x) := by
  refine ⟨⟨?_,?_,?_⟩,path_root h0,fun _ h => path_ends h⟩
  · intro j k hp
    obtain ⟨y,hy,he⟩ := mem_biUnion.mp hp
    exact (edge_bounds he).2.trans (Nat.succ_le_succ (hb _ hy))
  · intro x hx
    let R := S.filter (x ≤ ·)
    have hR : R.Nonempty := ⟨D,mem_filter.mpr ⟨hd,hx⟩⟩
    obtain ⟨hy,hle⟩ := mem_filter.mp (R.min'_mem hR)
    have hlo : low S (R.min' hR) ≤ x := (low_le_iff h0).mpr
      (fun z hz hz' => R.min'_le z (mem_filter.mpr ⟨hz,hz'⟩))
    obtain ⟨j,k,hp,hx⟩ := edge_cover hlo hle
    exact ⟨j,k,mem_biUnion.mpr ⟨_,hy,hp⟩,hx⟩
  · intro j k l m hp hq x hx hx'
    obtain ⟨y,hy,he⟩ := mem_biUnion.mp hp
    obtain ⟨z,hz,hf⟩ := mem_biUnion.mp hq
    obtain ⟨a,b⟩ := edge_owner h0 he hx
    obtain ⟨c,d⟩ := edge_owner h0 hf hx'
    have eq := le_antisymm (b z hz c) (d y hy a)
    subst z
    exact edge_unique he hf hx hx'

end XYSort.Trie
end

-- Solutions.TrieDictionary
section
namespace XYSort.Trie
open Finset
variable {S : Finset ℕ} {D x y z t r : ℕ}
theorem read_eq {T : Finset Record} {k : ℕ × ℕ} (r : Option ℕ)
    (h : ∀ y, (k,y) ∈ T ↔ r = some y) : read T k = r := by
  unfold read
  dsimp only
  split
  next yes =>
    let R := T.filter (fun e => e.1 = k)
    obtain ⟨⟨a,b⟩,hp,eq⟩ := mem_image.mp ((R.image Prod.snd).min'_mem (yes.image _))
    obtain ⟨he,hk⟩ := mem_filter.mp hp
    change a = k at hk
    subst a
    exact (congrArg some eq.symm).trans ((h b).mp he).symm
  next no =>
    cases r with
    | none => rfl
    | some y => exact (no ⟨(k,y),mem_filter.mpr ⟨(h y).mpr rfl,rfl⟩⟩).elim

theorem edge_mem {key : ℕ} {b : ℕ} :
    ((t,key),b) ∈ edgeRecords S D y r ↔
      b = r ∧ key = prefixBits D t y ∧ Starts (edge (low (nodes S D y) r) r) t := by
  constructor
  · intro h
    obtain ⟨⟨j,k⟩,hp,he⟩ := mem_image.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := he
    exact ⟨rfl,rfl,j,k,hp,rfl⟩
  · rintro ⟨rfl,rfl,j,k,hp,rfl⟩
    exact mem_image.mpr ⟨(j,k),hp,rfl⟩

theorem mem_dictionary {key : ℕ} :
    ((t,key),r) ∈ dictionary S D ↔
    ∃ y ∈ S, r ∈ nodes S D y ∧ key = prefixBits D t y ∧
      Starts (edge (low (nodes S D y) r) r) t := by
  constructor
  · intro h
    obtain ⟨y,hy,h⟩ := mem_biUnion.mp h
    obtain ⟨s,hs,h⟩ := mem_biUnion.mp h
    obtain ⟨rfl,eq,hp⟩ := edge_mem.mp h
    exact ⟨y,hy,hs,eq,hp⟩
  · rintro ⟨y,hy,hr,eq,hp⟩
    exact mem_biUnion.mpr ⟨y,hy,mem_biUnion.mpr ⟨r,hr,edge_mem.mpr ⟨rfl,eq,hp⟩⟩⟩

theorem node_bound (h : r ∈ nodes S D y) : r ≤ D := by
  simp only [nodes,mem_insert,mem_image] at h
  rcases h with rfl|rfl|⟨x,_,rfl⟩
  · exact Nat.zero_le _
  · rfl
  · exact lcp_le _ _ _

theorem edge_least {N : Finset ℕ} (h : Starts (edge (low N r) r) t) :
    t ≤ r ∧ ∀ s ∈ N, t ≤ s → r ≤ s := by
  obtain ⟨j,k,hp,rfl⟩ := h
  obtain ⟨lo,hi⟩ := edge_bounds hp
  have := (mem_Ico.mp (left_mem j k)).2
  refine ⟨by omega,?_⟩
  intro s hs hts
  by_contra! lt
  rw [low,if_neg (by omega)] at lo
  have up : s ≤ (N.filter (· < r)).sup id := le_sup (f := id) (mem_filter.mpr ⟨hs,lt⟩)
  omega

end XYSort.Trie
end

-- Solutions.TrieConsistent
section
namespace XYSort.Trie
open Finset
variable {S : Finset ℕ} {D y z t r s : ℕ}
private theorem nodes_transfer (bound : ∀ x ∈ S, x < 2^D) (hy : y ∈ S) (hz : z ∈ S)
    (h : r ≤ lcp D y z) (hr : r ∈ nodes S D y) : r ∈ nodes S D z := by
  simp only [nodes,mem_insert,mem_image] at hr ⊢
  rcases h.eq_or_lt with h|h
  · exact .inr (.inr ⟨y,hy,(lcp_symm D z y).trans h.symm⟩)
  rcases hr with hr | hr | ⟨x,hx,rfl⟩
  · exact .inl hr
  · exact .inr (.inl hr)
  · exact .inr (.inr ⟨x,hx,lcp_of_lt (bound y hy) (bound x hx) (bound z hz) h⟩)

/-- The two paths have exactly the same retained nodes through their LCP. -/
theorem nodes_common (bound : ∀ x ∈ S, x < 2^D) (hy : y ∈ S) (hz : z ∈ S)
    (h : r ≤ lcp D y z) : r ∈ nodes S D y ↔ r ∈ nodes S D z :=
  ⟨nodes_transfer bound hy hz h, nodes_transfer bound hz hy (h.trans_eq (lcp_symm D y z))⟩

theorem low_common (bound : ∀ x ∈ S, x < 2^D) (hy : y ∈ S) (hz : z ∈ S)
    (h : r ≤ lcp D y z) : low (nodes S D y) r = low (nodes S D z) r := by
  have same : (nodes S D y).filter (· < r) = (nodes S D z).filter (· < r) := by
    ext i
    by_cases hi : i < r
    · simp only [mem_filter,hi,and_true,nodes_common bound hy hz (hi.le.trans h)]
    · simp [hi]
  rw [low,low,same]

end XYSort.Trie
end

-- Solutions.TrieRead
section
namespace XYSort.Trie
open Finset
variable {S : Finset ℕ} {D x y z t r : ℕ}
/-- All the lookups on x can be analyzed on a single path. The choice
of path is used only in the proof, and need not itself be computed. -/
theorem ask_eq (bound : ∀ y ∈ S, y < 2^D) (hx : x < 2^D)
    (hz : z ∈ S) (best : ∀ y ∈ S, lcp D x y ≤ lcp D x z) :
    ask S D x = lookup (nodes S D z) (path (nodes S D z)) (lcp D x z) := by
  funext t
  apply read_eq
  intro r
  rw [mem_dictionary,lookup_eq_some]
  have h0 : 0 ∈ nodes S D z := by simp [nodes]
  constructor
  · rintro ⟨y,hy,hr,eq,hs⟩
    obtain ⟨le,first⟩ := edge_least hs
    have ht := le.trans (node_bound hr)
    have upper := (le_lcp ht eq).trans (best y hy)
    have he := eq.symm.trans (prefixBits_shorten upper (lcp_le _ _ _) (lcp_eq hx (bound _ hz)))
    have limit := first _ (show lcp D y z ∈ nodes S D y from mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hz))) (le_lcp ht he)
    have mem := (nodes_common bound hy hz limit).mp hr
    have first' : ∀ i ∈ nodes S D z, t ≤ i → r ≤ i := by
      intro i hi hti
      rcases le_total i (lcp D y z) with h|h
      · exact first _ ((nodes_common bound hy hz h).mpr hi) hti
      · exact limit.trans h
    rw [low_common bound hy hz limit] at hs
    exact ⟨upper,starts_path mem hs,mem,le,first'⟩
  · rintro ⟨le,start,hr,htr,hmin⟩
    exact ⟨z,hz,hr,prefixBits_shorten le (lcp_le _ _ _) (lcp_eq hx (bound _ hz)),
      (starts_edge_iff h0 hr htr hmin).mpr start⟩

theorem ask_laws (bound : ∀ y ∈ S, y < 2^D) (hx : x < 2^D) : LookupLaws (ask S D x) := by
  rcases S.eq_empty_or_nonempty with h|h
  · subst S
    have empty (t : ℕ) : ask ∅ D x t = none := by simp [ask,read,dictionary]
    constructor <;> intros <;> simp_all only [reduceCtorEq]
  obtain ⟨z,hz,best⟩ := exists_max_image S (lcp D x) h
  rw [ask_eq bound hx hz best]
  have h0 : 0 ∈ nodes S D z := by simp [nodes]
  have hd : D ∈ nodes S D z := by simp [nodes]
  obtain ⟨p,_,he⟩ := path_spec _ h0 hd (fun _ h => node_bound h)
  exact lookup_laws p hd he (lcp_le _ _ _)

theorem seek_cost (bound : ∀ y ∈ S, y < 2^D) (hx : x < 2^D) (H : Finset ℕ) :
    (seek S D x H).2 ≤ 2*(2*Nat.clog 2 (candidates D (depths D H)).card+1) :=
  (search_correct (ask_laws bound hx) _).1

end XYSort.Trie
end

-- Solutions.RangeLoop
section
namespace XYSort.RAM
open Finset
/-- Prefix cost, counting the guard, increment and jump in each iteration.
The final unsuccessful guard and exit jump add two further instructions. -/
def rangeCost (bodyCost : ℕ → ℕ) (m : ℕ) : ℕ :=
  (∑ i ∈ range m, bodyCost i) + 3*m

theorem rangeCost_succ (c : ℕ → ℕ) (i : ℕ) :
    rangeCost c (i+1) = rangeCost c i + c i + 3 := by
  unfold rangeCost
  rw [sum_range_succ]
  omega

theorem rangeCost_const (c m : ℕ) : rangeCost (fun _ => c) m = (c+3)*m := by
  simp [rangeCost]
  ring

variable {n cur last one base m : ℕ}
  (P : Program) (X Y : Fin n → ℝ)
/-- A loop invariant may include arbitrary conditions on registers and
memory. Body runtimes can vary with data and tape, with per-index bounds. -/
theorem exec_range_bounds (tape : ℕ → Fin (radix P n)) (s : Data)
    (body : Cmd) (I : ℕ → Data → Prop) (lo hi : ℕ → ℕ)
    (diff : cur ≠ last) (diff' : cur ≠ one)
    (pos : 0 < base+m) (space : base+m < radix P n)
    (start : s.reg cur = base) (stop : s.reg last = base+m-1) (unit : s.reg one = 1)
    (init : I 0 s)
    (body_ok : ∀ i < m, ∀ (a : Data) (w : ℕ → Fin (radix P n)),
      a.reg cur = base+i → a.reg last = base+m-1 → a.reg one = 1 → I i a →
      ∃ t b, Exec P X Y w body a t b ∧ lo i ≤ t ∧ t ≤ hi i ∧
        b.reg cur = base+i ∧ b.reg last = base+m-1 ∧ b.reg one = 1 ∧
        I (i+1) (b.write (radix P n) cur (base+i+1))) :
    ∃ t z, Exec P X Y tape (rangeLoop cur last one body) s t z ∧
      rangeCost lo m + 2 ≤ t ∧ t ≤ rangeCost hi m + 2 ∧
      z.reg cur = base+m ∧ z.reg last = base+m-1 ∧ z.reg one = 1 ∧ I m z := by
  have go (remaining i : ℕ) (he : i+remaining = m)
      (a : Data) (w : ℕ → Fin (radix P n))
      (hc : a.reg cur = base+i) (hl : a.reg last = base+m-1)
      (ho : a.reg one = 1) (inv : I i a) :
      ∃ t z, Exec P X Y w (rangeLoop cur last one body) a t z ∧
        rangeCost lo m + 2 ≤ rangeCost lo i + t ∧
        rangeCost hi i + t ≤ rangeCost hi m + 2 ∧
        z.reg cur = base+m ∧ z.reg last = base+m-1 ∧ z.reg one = 1 ∧ I m z := by
    induction remaining generalizing i a w with
    | zero =>
      rw [Nat.add_zero] at he
      subst i
      exact ⟨2,a,.whileFalse (by omega),le_rfl,le_rfl,hc,hl,ho,inv⟩
    | succ remaining ih =>
      obtain ⟨t,b,hb,low,high,bc,bl,bo,bI⟩ :=
        body_ok i (by omega) a (dropTape w 1) hc hl ho inv
      let d := b.write (radix P n) cur (base+i+1)
      have hinc : base+i+1 < radix P n := by omega
      have dc : d.reg cur = base+(i+1) := by
        rw [← Nat.add_assoc]
        simp [d,Data.write,Nat.mod_eq_of_lt hinc]
      have dl : d.reg last = base+m-1 := by simp [d,Data.write,diff.symm,bl]
      have do' : d.reg one = 1 := by simp [d,Data.write,diff'.symm,bo]
      have bodyExec : Exec P X Y (dropTape w 1) (.seq body (.bin cur .add cur one)) a (t+1) d := by
        apply Exec.seq hb
        change Exec _ _ _ _ _ _ _ (b.write _ _ _)
        rw [show base+i+1 = b.reg cur + b.reg one by rw [bc,bo]]
        exact .prim (.bin cur .add cur one)
      obtain ⟨u,z,hz,hlo,hhi,post⟩ := ih (i+1) (by omega) d
        (dropTape w (1+(t+1)+1)) dc dl do' bI
      rw [rangeCost_succ] at hlo hhi
      exact ⟨_,z,.whileTrue (by omega) bodyExec hz,by omega,by omega,post⟩
  simpa [rangeCost] using go m 0 (by omega) s tape start stop unit init

/-- Constant-cost loop body, with exact total running time. -/
theorem exec_range (tape : ℕ → Fin (radix P n)) (s : Data)
    (body : Cmd) (I : ℕ → Data → Prop) (cost : ℕ)
    (diff : cur ≠ last) (diff' : cur ≠ one)
    (pos : 0 < base+m) (space : base+m < radix P n)
    (start : s.reg cur = base) (stop : s.reg last = base+m-1) (unit : s.reg one = 1)
    (init : I 0 s)
    (body_ok : ∀ i < m, ∀ (a : Data) (w : ℕ → Fin (radix P n)),
      a.reg cur = base+i → a.reg last = base+m-1 → a.reg one = 1 → I i a →
      ∃ b, Exec P X Y w body a cost b ∧
        b.reg cur = base+i ∧ b.reg last = base+m-1 ∧ b.reg one = 1 ∧
        I (i+1) (b.write (radix P n) cur (base+i+1))) :
    ∃ z, Exec P X Y tape (rangeLoop cur last one body) s ((cost+3)*m+2) z ∧
      z.reg cur = base+m ∧ z.reg last = base+m-1 ∧ z.reg one = 1 ∧ I m z := by
  have step (i) (h : i < m) (a : Data) (w : ℕ → Fin (radix P n))
      (hc : a.reg cur = base+i) (hl : a.reg last = base+m-1)
      (ho : a.reg one = 1) (inv : I i a) := body_ok i h a w hc hl ho inv
  obtain ⟨t,z,hz,hlo,hhi,post⟩ := exec_range_bounds P X Y tape s body I
    (fun _ => cost) (fun _ => cost) diff diff' pos space start stop unit init (by
      intro i h a w hc hl ho inv
      obtain ⟨b,hb,rest⟩ := step i h a w hc hl ho inv
      exact ⟨_,b,hb,le_rfl,le_rfl,rest⟩)
  rw [rangeCost_const] at hlo hhi
  exact ⟨z,le_antisymm hhi hlo ▸ hz,post⟩

end XYSort.RAM
end

-- Solutions.GuardedOutput
section
namespace XYSort.RAM
open Finset
variable {n t u : ℕ} {P : Program} {X Y : Fin n → ℝ}
  {tape : ℕ → Fin (radix P n)} {body : Cmd} {s a b : Data}
/-- Two derivations at the same state and tape agree on runtime and result. -/
theorem Exec.unique (h : Exec P X Y tape body s t a) (h' : Exec P X Y tape body s u b) :
    t = u ∧ a = b := by
  induction h generalizing u b with
  | skip => cases h'; exact ⟨rfl,rfl⟩
  | prim => cases h'; exact ⟨rfl,rfl⟩
  | seq _ _ first second =>
    cases h' with
    | seq x y =>
      obtain ⟨rfl,rfl⟩ := first x
      obtain ⟨rfl,rfl⟩ := second y
      exact ⟨rfl,rfl⟩
  | ifTrue h _ ih =>
    cases h' with
    | ifTrue _ x => obtain ⟨rfl,rfl⟩ := ih x; exact ⟨rfl,rfl⟩
    | ifFalse he _ => exact (he h).elim
  | ifFalse h _ ih =>
    cases h' with
    | ifFalse _ x => obtain ⟨rfl,rfl⟩ := ih x; exact ⟨rfl,rfl⟩
    | ifTrue he _ => exact (h he).elim
  | whileFalse h =>
    cases h' with
    | whileFalse => exact ⟨rfl,rfl⟩
    | whileTrue he _ _ => exact (h he).elim
  | whileTrue h _ _ first second =>
    cases h' with
    | whileFalse he => exact (he h).elim
    | whileTrue _ x y =>
      obtain ⟨rfl,rfl⟩ := first x
      obtain ⟨rfl,rfl⟩ := second y
      exact ⟨rfl,rfl⟩

end XYSort.RAM
end

-- Solutions.MergeInterface
section
namespace XYSort.RAM.MS
variable {n : ℕ}
def Frame (s z : Data) (u l : ℕ) : Prop :=
  ∀ i, i < u ∨ u+l ≤ i → z.mem i = s.mem i

end XYSort.RAM.MS
end

-- Solutions.Clocked
section
namespace XYSort.RAM
def clockCost (cmd : Cmd) : ℕ := (clock cmd).size

private theorem clock_chain {a b c U V t u : ℕ} (hab : b ≤ a) (hbc : c ≤ b)
    (ht : t ≤ U*(a-b+1)) (hu : u ≤ V*(b-c+1)) :
    t+u ≤ (U+V)*(a-c+1) := by
  rw [Nat.add_mul]
  exact Nat.add_le_add (ht.trans (Nat.mul_le_mul_left _ (by omega)))
    (hu.trans (Nat.mul_le_mul_left _ (by omega)))

private theorem clock_add {a b U V t : ℕ} (hs : U+2 ≤ V) (ht : t ≤ U*(a-b+1)) :
    t+2 ≤ V*(a-b+1) := by
  apply le_trans _ (Nat.mul_le_mul_right _ hs)
  rw [Nat.add_mul]
  omega

private theorem clock_step {a b c K t u : ℕ} (hab : b < a) (hbc : c ≤ b)
    (ht : t ≤ K*(a-1-b+1)) (hu : u ≤ (K+7)*(b-c+1)) :
    1+(1+(1+t))+1+u ≤ (K+7)*(a-c+1) := by
  rw [show a-c+1 = (a-b)+(b-c+1) by omega, Nat.mul_add, Nat.add_mul]
  rw [show a-1-b+1 = a-b by omega] at ht
  omega

variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
private def CoreBound (cmd : Cmd) : Prop :=
  ∀ (s : Data) (w : ℕ → Fin (radix P n)), s.reg 42 = 1 → s.reg 41 + 1 < radix P n →
    ∃ t z, Exec P X Y w cmd s t z ∧ z.reg 40 = s.reg 40 ∧ z.reg 41 ≤ s.reg 41 ∧
      z.reg 42 = 1 ∧ t ≤ cmd.size * (s.reg 41 - z.reg 41 + 1)

private theorem clock_prim (p : Prim) (hp : p.clockSafe = true) :
    CoreBound P X Y (.prim p) := by
  intro s w h1 _
  have keep (j : ℕ) (hj : j = 40 ∨ j = 41 ∨ j = 42) :
      (p.eval P X Y s (w 0)).reg j = s.reg j := by
    cases p <;> simp [Prim.clockSafe,Prim.eval,Data.write,Data.store] at hp ⊢ <;>
      omega
  refine ⟨1,_,.prim p,keep 40 (by decide),(keep 41 (by decide)).le,
    (keep 42 (by decide)).trans h1,?_⟩
  simp [Cmd.size,keep 41 (by decide)]

private theorem clock_loop (x y : ℕ) (body : Cmd) (hb : CoreBound P X Y body)
    (s : Data) (w : ℕ → Fin (radix P n)) (h1 : s.reg 42 = 1)
    (space : s.reg 41+1 < radix P n) :
    ∃ t z, Exec P X Y w (clockLoop x y body) s t z ∧ z.reg 40 = s.reg 40 ∧
      z.reg 41 ≤ s.reg 41 ∧ t ≤ (body.size+7) * (s.reg 41 - z.reg 41 + 1) := by
  generalize hd : s.reg 41 = d
  induction d using Nat.strong_induction_on generalizing s w with
  | h d ih =>
    subst d
    by_cases hg : s.reg 42 ≤ s.reg 41
    · by_cases orig : s.reg x ≤ s.reg y
      · let a := s.write (radix P n) 41 (s.reg 41+radix P n-s.reg 42)
        have spend : a.reg 41 = s.reg 41 - 1 := by
          change (s.reg 41+radix P n-s.reg 42) % radix P n = _
          rw [show s.reg 41+radix P n-s.reg 42 = radix P n+(s.reg 41-1) by omega,
            Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
        have dec : Exec P X Y (dropTape (dropTape w 1) 1) (.bin 41 .sub 41 42) s 1 a := .prim _
        obtain ⟨t,b,he,b40,b41,b42,ht⟩ :=
          hb a (dropTape (dropTape (dropTape w 1) 1) 1) h1 (by omega)
        have less : b.reg 41 < s.reg 41 := by omega
        obtain ⟨u,z,loop,z40,z41,hu⟩ := ih _ less b
          (dropTape w (1+(1+(1+t))+1)) b42 (by omega) rfl
        rw [spend] at ht
        exact ⟨_,z,.whileTrue hg (.ifTrue orig (.seq dec he)) loop,
          z40.trans b40, z41.trans less.le, clock_step less z41 ht hu⟩
      · let a := s.write (radix P n) 42 (s.reg 41+s.reg 42)
        have exit : ¬ a.reg 42 ≤ a.reg 41 := by
          change ¬ (s.reg 41+s.reg 42) % radix P n ≤ s.reg 41
          rw [h1,Nat.mod_eq_of_lt space]
          omega
        refine ⟨7,a,.whileTrue hg (.ifFalse orig (.prim (.bin 42 .add 41 42))) (.whileFalse exit),
          rfl,le_rfl,?_⟩
        change 7 ≤ (body.size+7)*(s.reg 41-s.reg 41+1)
        simp
    · exact ⟨2,s,.whileFalse hg,rfl,le_rfl,by simp⟩

private theorem clock_core (cmd : Cmd) (safe : ClockSafe cmd) :
    CoreBound P X Y (clockCore cmd) := by
  induction cmd with
  | skip =>
    intro s w h1 _
    exact ⟨_,s,.skip,rfl,le_rfl,h1,Nat.zero_le _⟩
  | prim p => exact clock_prim P X Y p safe
  | seq a b ia ib =>
    simp only [ClockSafe,Cmd.clockSafe,Bool.and_eq_true] at safe
    intro s w h1 space
    obtain ⟨t,b',hb,b40,b41,b42,ht⟩ := ia safe.1 s w h1 space
    obtain ⟨u,z,hz,z40,z41,z42,hu⟩ := ib safe.2 b' (dropTape w t) b42 (by omega)
    exact ⟨_,z,.seq hb hz,z40.trans b40,z41.trans b41,z42,clock_chain b41 z41 ht hu⟩
  | ifLE x y a b ia ib =>
    simp only [ClockSafe,Cmd.clockSafe,Bool.and_eq_true] at safe
    intro s w h1 space
    by_cases hg : s.reg x ≤ s.reg y
    · obtain ⟨t,z,hz,z40,z41,z42,ht⟩ := ia safe.1 s (dropTape w 1) h1 space
      refine ⟨_,z,.ifTrue hg hz,z40,z41,z42,le_trans (by omega : 1+t ≤ t+2)
        (clock_add ?_ ht)⟩
      simp only [clockCore, Cmd.size]
      omega
    · obtain ⟨t,z,hz,z40,z41,z42,ht⟩ := ib safe.2 s (dropTape w 1) h1 space
      refine ⟨_,z,.ifFalse hg hz,z40,z41,z42,le_trans (by omega : 1+t+1 ≤ t+2)
        (clock_add ?_ ht)⟩
      simp only [clockCore, Cmd.size]
      omega
  | whileLE x y a ih =>
    intro s w h1 space
    obtain ⟨t,z,hz,z40,z41,ht⟩ := clock_loop P X Y x y (clockCore a) (ih safe) s w h1 space
    let r := z.write (radix P n) 42 1
    have reset : Exec P X Y (dropTape w t) (.const 42 1) z 1 r := .prim _
    refine ⟨_,r,.seq hz reset,z40,z41,Nat.mod_eq_of_lt (by omega),?_⟩
    have he : (clockCore (.whileLE x y a)).size = (clockCore a).size + 7 + 1 := by
      simp only [clockCore,clockLoop,Cmd.size,Cmd.const,Cmd.bin]
      omega
    rw [he]
    exact clock_chain z41 (le_refl (z.reg 41)) ht (by simp)

theorem exec_clock_full (tape : ℕ → Fin (radix P n)) (s : Data) (cmd : Cmd)
    (safe : ClockSafe cmd) (space : s.reg 41 + 1 < radix P n) :
    ∃ t z, Exec P X Y tape (clock cmd) s t z ∧ z.reg 40 = s.reg 40 ∧
      z.reg 41 ≤ s.reg 41 ∧ z.reg 42 = 1 ∧ t ≤ clockCost cmd * (s.reg 41 - z.reg 41 + 1) := by
  let a := s.write (radix P n) 42 1
  have init : Exec P X Y tape (.const 42 1) s 1 a := .prim _
  obtain ⟨t,z,hz,z40,z41,z42,ht⟩ := clock_core P X Y cmd safe a (dropTape tape 1)
    (Nat.mod_eq_of_lt (by omega)) space
  refine ⟨_,z,.seq init hz,z40,z41,z42,?_⟩
  exact clock_chain (le_refl (s.reg 41)) z41 (by simp : 1 ≤ 1*(s.reg 41-s.reg 41+1)) ht

end XYSort.RAM
end

-- Solutions.ClockSim
section
namespace XYSort.RAM
/-- The source and instrumented states agree on ordinary registers and memory. -/
structure ClockAgree (s a : Data) : Prop where
  mem : a.mem = s.mem
  reg : ∀ j, clockOrdinary j = true → a.reg j = s.reg j

variable {n t u : ℕ} {P : Program} {X Y : Fin n → ℝ} {s a b z : Data}
  {tape : ℕ → Fin (radix P n)} {cmd : Cmd}
theorem ClockAgree.refl (s : Data) : ClockAgree s s := ⟨rfl,fun _ _ => rfl⟩

theorem ClockAgree.protected_write (h : ClockAgree s a) {j : ℕ}
    (hj : clockOrdinary j = false) (B v : ℕ) : ClockAgree s (a.write B j v) := by
  refine ⟨h.mem,fun i hi => ?_⟩
  have ne : i ≠ j := by rintro rfl; simp [hi] at hj
  exact (show (a.write B j v).reg i = a.reg i from if_neg ne).trans (h.reg i hi)

theorem ClockAgree.write (h : ClockAgree s a) (B d v : ℕ) :
    ClockAgree (s.write B d v) (a.write B d v) := by
  refine ⟨h.mem,fun i hi => ?_⟩
  simp [Data.write,h.reg i hi]

private theorem ClockAgree.readSum_eq (h : ClockAgree s a) (X Y : Fin n → ℝ)
    {l : List (Bool × ℕ)} (hl : l.all (fun p => clockOrdinary p.2) = true) :
    readSum X Y (a.atPC 0) l = readSum X Y (s.atPC 0) l := by
  unfold readSum
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨side,j⟩ hj
  simp only [Data.atPC,h.reg j (List.all_eq_true.mp hl (side,j) hj)]
  rfl

private theorem ClockAgree.eval (h : ClockAgree s a) (X Y : Fin n → ℝ)
    (p : Prim) (det : p.clockDeterministic = true) (v w : Fin (radix P n)) :
    ClockAgree (p.eval P X Y s v) (p.eval P X Y a w) := by
  cases p with
  | const d i => exact h.write _ _ _
  | bin d op i j =>
    obtain ⟨hi,hj⟩ := Bool.and_eq_true _ _ |>.mp det
    simp only [Prim.eval,h.reg i hi,h.reg j hj]
    exact h.write _ _ _
  | load d i =>
    simp only [Prim.eval,h.mem,h.reg i det]
    exact h.write _ _ _
  | store i j =>
    obtain ⟨hi,hj⟩ := Bool.and_eq_true _ _ |>.mp det
    exact ⟨by simp only [Prim.eval,Data.store,h.mem,h.reg i hi,h.reg j hj],h.reg⟩
  | random d => cases det
  | query d l r =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true _ _ |>.mp det
    simp only [Prim.eval,h.readSum_eq X Y hl,h.readSum_eq X Y hr]
    exact h.write _ _ _

private theorem clock_preserves (p : Prim) (safe : p.clockSafe = true)
    (X Y : Fin n → ℝ) (a : Data) (w : Fin (radix P n))
    (j : ℕ) (hj : j = 40 ∨ j = 41 ∨ j = 42) :
    (p.eval P X Y a w).reg j = a.reg j := by
  cases p <;> simp [Prim.clockSafe,Prim.eval,Data.write,Data.store] at safe ⊢ <;> omega

private theorem prepend_loop {x y : ℕ} {body post : Cmd}
    (guard : s.reg x ≤ s.reg y)
    (step : Exec P X Y (dropTape tape 1) body s t b)
    (tail : Exec P X Y (dropTape tape (1+t+1)) (.seq (.whileLE x y body) post) b u z) :
    ∃ v, Exec P X Y tape (.seq (.whileLE x y body) post) s v z := by
  have drops (i j : ℕ) : dropTape (dropTape tape i) j = dropTape tape (i+j) := by
    funext k
    simp only [dropTape,Nat.add_assoc]
  cases tail with
  | seq loop reset =>
    rw [drops] at reset
    exact ⟨_,.seq (.whileTrue guard step loop) reset⟩

/-- Simulation invariant. At most the original runtime in fuel can be
spent, so each suffix in the source derivation still has sufficient fuel. -/
theorem Exec.clock_core_sim (e : Exec P X Y tape cmd s t z)
    (safe : ClockSafe cmd) (det : ClockDeterministic cmd)
    (h : ClockAgree s a) (one : a.reg 42 = 1) (fuel : t ≤ a.reg 41)
    (space : a.reg 41 + 1 < radix P n) (other : ℕ → Fin (radix P n)) :
    ∃ u y, Exec P X Y other (clockCore cmd) a u y ∧ ClockAgree z y ∧
      y.reg 40 = a.reg 40 ∧ y.reg 42 = 1 ∧ y.reg 41 ≤ a.reg 41 ∧
      a.reg 41 ≤ y.reg 41+t := by
  induction e generalizing a other with
  | skip => exact ⟨_,a,.skip,h,rfl,one,le_rfl,le_rfl⟩
  | @prim tape s p =>
    have keep := clock_preserves p safe X Y a (other 0)
    exact ⟨_,_,.prim p,h.eval X Y p det (tape 0) (other 0),keep 40 (by decide),
      (keep 42 (by decide)).trans one,(keep 41 (by decide)).le,
      (keep 41 (by decide)).symm.le.trans (Nat.le_add_right _ _)⟩
  | seq _ _ ia ib =>
    obtain ⟨sa,sb⟩ := Bool.and_eq_true _ _ |>.mp safe
    obtain ⟨da,db⟩ := Bool.and_eq_true _ _ |>.mp det
    obtain ⟨t,b,hb,agree,b40,b42,b41,blo⟩ := ia sa da h one (by omega) space other
    obtain ⟨u,y,hy,out,y40,y42,y41,ylo⟩ :=
      ib sb db agree b42 (by omega) (by omega) (dropTape other t)
    exact ⟨_,y,.seq hb hy,out,y40.trans b40,y42,y41.trans b41,by omega⟩
  | @ifTrue _ x y _ _ _ _ _ guard _ ih =>
    obtain ⟨sa,_⟩ := Bool.and_eq_true _ _ |>.mp safe
    simp only [ClockDeterministic,Cmd.clockDeterministic,Bool.and_eq_true] at det
    obtain ⟨⟨dx,dy⟩,da,_⟩ := det
    obtain ⟨u,b,hb,out,b40,b42,b41,blo⟩ := ih sa da h one (by omega) space (dropTape other 1)
    have g : a.reg x ≤ a.reg y := by rw [h.reg x dx,h.reg y dy]; exact guard
    exact ⟨_,b,.ifTrue g hb,out,b40,b42,b41,by omega⟩
  | @ifFalse _ x y _ _ _ _ _ guard _ ih =>
    obtain ⟨_,sb⟩ := Bool.and_eq_true _ _ |>.mp safe
    simp only [ClockDeterministic,Cmd.clockDeterministic,Bool.and_eq_true] at det
    obtain ⟨⟨dx,dy⟩,_,db⟩ := det
    obtain ⟨u,b,hb,out,b40,b42,b41,blo⟩ := ih sb db h one (by omega) space (dropTape other 1)
    have g : ¬a.reg x ≤ a.reg y := by rw [h.reg x dx,h.reg y dy]; exact guard
    exact ⟨_,b,.ifFalse g hb,out,b40,b42,b41,by omega⟩
  | @whileFalse _ x y _ body guard =>
    simp only [ClockDeterministic,Cmd.clockDeterministic,Bool.and_eq_true] at det
    have g : ¬a.reg x ≤ a.reg y := by rw [h.reg x det.1.1,h.reg y det.1.2]; exact guard
    let b := a.write (radix P n) 42 (a.reg 41+a.reg 42)
    have exit : ¬ b.reg 42 ≤ b.reg 41 := by
      change ¬ (a.reg 41+a.reg 42) % radix P n ≤ a.reg 41
      rw [one,Nat.mod_eq_of_lt space]
      omega
    have loop : Exec P X Y other (clockLoop x y (clockCore body)) a 7 b :=
      .whileTrue (by omega) (.ifFalse g (.prim (.bin 42 .add 41 42))) (.whileFalse exit)
    have agree : ClockAgree _ b := h.protected_write (j := 42) rfl _ _
    let r := b.write (radix P n) 42 1
    have reset : Exec P X Y (dropTape other 7) (.const 42 1) b 1 r := .prim _
    exact ⟨_,r,.seq loop reset,agree.protected_write (j := 42) rfl _ _,rfl,
      Nat.mod_eq_of_lt (by omega),le_rfl,Nat.le_add_right _ _⟩
  | @whileTrue _ x y body _ _ _ _ _ guard _ _ first rest =>
    have parts := det
    simp only [ClockDeterministic,Cmd.clockDeterministic,Bool.and_eq_true] at parts
    have g : a.reg x ≤ a.reg y := by rw [h.reg x parts.1.1,h.reg y parts.1.2]; exact guard
    let d := a.write (radix P n) 41 (a.reg 41+radix P n-a.reg 42)
    have spend : d.reg 41 = a.reg 41-1 := by
      change (a.reg 41+radix P n-a.reg 42) % radix P n = _
      rw [show a.reg 41+radix P n-a.reg 42 = radix P n+(a.reg 41-1) by omega,
        Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
    have hd : ClockAgree _ d := h.protected_write (j := 41) rfl _ _
    have dec : Exec P X Y (dropTape (dropTape other 1) 1) (.bin 41 .sub 41 42) a 1 d := .prim _
    obtain ⟨t,b,hb,agree,b40,b42,b41,blo⟩ :=
      first safe parts.2 hd one (by omega) (by omega) (dropTape (dropTape (dropTape other 1) 1) 1)
    obtain ⟨u,r,hr,out,r40,r42,r41,rlo⟩ := rest safe det agree b42 (by omega) (by omega)
      (dropTape other (1+(1+(1+t))+1))
    obtain ⟨v,hv⟩ := prepend_loop (x := 42) (y := 41) (tape := other) (s := a)
      (body := .ifLE x y (.seq (.bin 41 .sub 41 42) (clockCore body)) (.bin 42 .add 41 42))
      (post := .const 42 1) (by omega) (.ifTrue g (.seq dec hb)) hr
    exact ⟨v,r,hv,out,r40.trans b40,r42,by omega,by omega⟩

end XYSort.RAM
end

-- Solutions.CountInterface
section
namespace XYSort.RAM.Count
open Finset
def At (s : Data) (a : ℕ) (xs : List ℕ) := ∀ i (h : i < xs.length), s.mem (a+i) = xs[i]

def Table (s : Data) (d K : ℕ) (c : ℕ → ℕ) := ∀ i < K, s.mem (d+i) = c i

def Keys (s : Data) (e : ℕ) (k : ℕ → ℕ) (xs : List ℕ) :=
  ∀ x ∈ xs, s.mem (e+x) = k x

def Regs (s : Data) (a d m K e w b : ℕ) :=
  s.reg 22 = a ∧ s.reg 23 = d ∧ s.reg 24 = m ∧ s.reg 25 = K ∧
  s.reg 26 = e ∧ s.reg 27 = w ∧ s.reg 28 = b

def digit (k : ℕ → ℕ) (w K x : ℕ) := (k x / w) % K

def hits (xs : List ℕ) (f : ℕ → ℕ) (i : ℕ) := (xs.filter fun x => f x == i).length

def ClearSpec (cmd : Cmd) : Prop :=
  ∀ {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (d K : ℕ), d+K < radix P n → 0 < K →
    MS.Base n s → s.reg 23 = d → s.reg 25 = K →
    ∃ t ≤ 30*(K+1), ∃ z, Exec P X Y tape cmd s t z ∧
      MS.Stable s z 21 ∧ MS.Frame s z d K ∧ Table z d K (fun _ => 0)

def PrefixSpec (cmd : Cmd) : Prop :=
  ∀ {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (d K b m : ℕ) (c : ℕ → ℕ),
    d+K < radix P n → b+m < radix P n → 0 < K →
    MS.Base n s → s.reg 23 = d → s.reg 25 = K → s.reg 28 = b →
    Table s d K c → (∑ i ∈ range K, c i) = m →
    ∃ t ≤ 30*(K+1), ∃ z, Exec P X Y tape cmd s t z ∧
      MS.Stable s z 21 ∧ MS.Frame s z d K ∧ Table z d K (fun i => b+∑ j ∈ range i, c j)

def CountSpec (cmd : Cmd) : Prop :=
  ∀ {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (a d K e w b : ℕ) (k : ℕ → ℕ) (xs : List ℕ),
    a+xs.length < radix P n → d+K < radix P n → 0 < K → 0 < w → w < radix P n →
    MS.Apart a xs.length d K → (∀ x ∈ xs, e+x < radix P n ∧ k x < radix P n ∧ (e+x < d ∨ d+K ≤ e+x)) →
    MS.Base n s → Regs s a d xs.length K e w b →
    At s a xs → Keys s e k xs → Table s d K (fun _ => 0) →
    ∃ t ≤ 40*(xs.length+1), ∃ z, Exec P X Y tape cmd s t z ∧
      MS.Stable s z 21 ∧ MS.Frame s z d K ∧ Table z d K (hits xs (digit k w K))

def bins (xs : List ℕ) (f : ℕ → ℕ) (K : ℕ) :=
  (List.range K).flatMap fun i => xs.filter (fun x => f x == i)

def pos (xs : List ℕ) (f : ℕ → ℕ) (i : Fin xs.length) :=
  (∑ j ∈ range (f xs[i]), hits xs f j) + hits (xs.take i.val) f (f xs[i])

def ScatterSpec (cmd : Cmd) : Prop :=
  ∀ {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (a d K e w b : ℕ) (k : ℕ → ℕ) (xs ys : List ℕ),
    a+xs.length < radix P n → d+K < radix P n → b+xs.length < radix P n →
    0 < K → 0 < w → w < radix P n →
    MS.Apart a xs.length d K → MS.Apart a xs.length b xs.length → MS.Apart d K b xs.length →
    (∀ x ∈ xs, e+x < radix P n ∧ k x < radix P n ∧ (e+x < d ∨ d+K ≤ e+x) ∧
      (e+x < b ∨ b+xs.length ≤ e+x)) →
    MS.Base n s → Regs s a d xs.length K e w b → At s a xs → Keys s e k xs →
    let f := digit k w K
    Table s d K (fun i => b+∑ j ∈ range i, hits xs f j) →
    ys.length = xs.length → Function.Injective (pos xs f) →
    (∀ i, ∃ h : pos xs f i < ys.length, ys[pos xs f i] = xs[i]) →
    ∃ t ≤ 50*(xs.length+1), ∃ z, Exec P X Y tape cmd s t z ∧ MS.Stable s z 21 ∧
      (∀ i, (i < d ∨ d+K ≤ i) → (i < b ∨ b+xs.length ≤ i) → z.mem i = s.mem i) ∧ At z b ys

def DigitSpec (cmd : Cmd) : Prop :=
  ∀ {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (a d K e w b : ℕ) (k : ℕ → ℕ) (xs : List ℕ),
    a+xs.length < radix P n → d+K < radix P n → b+xs.length < radix P n →
    0 < K → 0 < w → w < radix P n →
    MS.Apart a xs.length d K → MS.Apart a xs.length b xs.length → MS.Apart d K b xs.length →
    (∀ x ∈ xs, e+x < radix P n ∧ k x < radix P n ∧ (e+x < d ∨ d+K ≤ e+x) ∧
      (e+x < b ∨ b+xs.length ≤ e+x)) →
    MS.Base n s → Regs s a d xs.length K e w b → At s a xs → Keys s e k xs →
    ∃ t ≤ 100*(xs.length+K+2), ∃ z, Exec P X Y tape cmd s t z ∧ MS.Stable s z 21 ∧
      (∀ i, (i < d ∨ d+K ≤ i) → (i < b ∨ b+xs.length ≤ i) → z.mem i = s.mem i) ∧
      At z b (bins xs (digit k w K) K)

end XYSort.RAM.Count
end

-- Solutions.Carry
section
namespace XYSort.Carry
open Finset
def carry (s a b : ℕ) := if 2^s - 1 - suffix s b < suffix s a then 1 else 0

theorem suffix_lt (s a : ℕ) : suffix s a < 2^s := Nat.mod_lt _ (Nat.two_pow_pos _)

/-- The sum of complementary suffixes is all ones, even when s is zero. -/
theorem complementary {s D b : ℕ} (hs : s ≤ D) (hb : b < 2^D) :
    suffix s (complement D b) = 2^s - 1 - suffix s b := by
  let x := suffix s (complement D b) + suffix s b + 1
  have hi : x < 2^s + 2^s := by
    unfold x
    have h1 := suffix_lt s (complement D b)
    have h2 := suffix_lt s b
    omega
  have re : (complement D b + b + 1) = 2^D := by unfold complement; omega
  have eq : x % 2^s = 0 := by
    unfold x suffix
    rw [← Nat.mod_add_mod, Nat.mod_add_mod (complement D b),
        Nat.add_mod_mod, Nat.mod_add_mod, re]
    exact Nat.dvd_iff_mod_eq_zero.mp (Nat.pow_dvd_pow 2 hs)
  have h : 2^s ≤ x := by
    by_contra! h
    rw [Nat.mod_eq_of_lt h] at eq
    unfold x at eq
    omega
  rw [Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt (show x - 2^s < 2^s by omega)] at eq
  unfold x at h eq
  omega

theorem div_sum (s a b : ℕ) :
    (a + b) / 2^s = a / 2^s + b / 2^s + carry s a b := by
  rw [Nat.add_div (Nat.two_pow_pos s)]
  have hb := suffix_lt s b
  have h : 2^s ≤ suffix s a + suffix s b ↔ 2^s - 1 - suffix s b < suffix s a := by omega
  unfold suffix at h
  rw [if_congr h rfl rfl]
  rfl

/-- A block above the old suffix is the more significant part of the key. -/
theorem suffix_extend (s width a : ℕ) :
    suffix (s+width) a = suffix s a + 2^s * segment s width a := by
  unfold suffix segment
  rw [Nat.pow_add,Nat.mod_mul]

abbrev Earlier (h l h' l' : ℕ) := h < h' ∨ h = h' ∧ l < l'

theorem lex_digits {B x y : ℕ} (hx : x < B) (hy : y < B) (u v : ℕ) :
    x + B * u < y + B * v ↔ Earlier u x v y := by
  have strict (i j a b : ℕ) (ha : a < B) (hij : i < j) : a + B * i < b + B * j := by
    have h := Nat.mul_le_mul_left B (show i+1 ≤ j from hij)
    rw [Nat.mul_succ] at h
    omega
  rcases lt_trichotomy u v with h|h|h
  · exact iff_of_true (strict u v x y hx h) (.inl h)
  · subst v
    simp [Earlier]
  · unfold Earlier
    have hs := strict v u y x hy h
    omega

variable {I : Type} [Fintype I]
variable {n : ℕ}
theorem stored_top {D a ℓ k : ℕ} (ha : a < 2^D) (hk : D ≤ k*ℓ) (q : ℕ) :
    stored ℓ q a k = 0 := by
  have low : a < 2^(k*ℓ) := ha.trans_le (Nat.pow_le_pow_right (by decide) hk)
  simp [stored,Nat.div_eq_of_lt low]

theorem append_mod (q a s w : ℕ) :
    ((a / 2^(s+w) % q) * 2^w + segment s w a) % q = a / 2^s % q := by
  rw [Nat.pow_add,← Nat.div_div_eq_div_mul,← Nat.mod_add_mod,Nat.mod_mul_mod,
      Nat.mod_add_mod,Nat.mul_comm _ (2^w),segment,Nat.div_add_mod]

/-- Preprocessing appends one entire block per step, most significant first. -/
theorem stored_succ (ℓ q a k : ℕ) :
    (stored ℓ q a (k+1) * 2^ℓ + block ℓ k a) % q = stored ℓ q a k := by
  unfold stored
  rw [Nat.succ_mul]
  exact append_mod q a (k*ℓ) ℓ

end XYSort.Carry
end

-- Solutions.WordTable
section
namespace XYSort.RAM.WT
open Carry MS
def InvRegs (s : Data) (a m r : ℕ) := s.reg 22 = a ∧ s.reg 24 = m ∧ s.reg 29 = r

def InvSpec (cmd : Cmd) :=
  ∀ {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (a m r : ℕ) (xs : List ℕ),
    0 < m → a+m < radix P n → r+m < radix P n → Apart a m r m →
    Base n s → InvRegs s a m r → Count.At s a xs → xs.Perm (List.range m) →
    ∃ t ≤ 30*m+10, ∃ z, Exec P X Y tape cmd s t z ∧ Stable s z 21 ∧ Frame s z r m ∧ Index z r xs

/-- Scratch is two m-word buffers followed by a 2^w-word directory. -/
def RankRegs (s : Data) (a m w t r h : ℕ) :=
  s.reg 22 = h ∧ s.reg 24 = m ∧ s.reg 25 = 2^w ∧ s.reg 26 = a ∧
  s.reg 29 = r ∧ s.reg 30 = t

def RankSpec (cmd : Cmd) :=
  ∀ {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (a m w t r h : ℕ) (x : ℕ → ℕ),
    0 < m → 0 < t → 0 < w →
    a+t*m ≤ r → r+(t+1)*m ≤ h → h+2*m+2^w < radix P n →
    Base n s → RankRegs s a m w t r h → Digits s a m w t x →
    ∃ u ≤ 400*(t+1)*(m+2^w+1), ∃ z, Exec P X Y tape cmd s u z ∧ Stable s z 32 ∧
      Frame s z r (h+2*m+2^w-r) ∧ Ranks z r m w t x

def ResRegs (s : Data) (a m w t q b : ℕ) :=
  s.reg 22 = a ∧ s.reg 23 = b ∧ s.reg 24 = m ∧ s.reg 25 = 2^w ∧
  s.reg 26 = q ∧ s.reg 27 = t

def ResSpec (cmd : Cmd) :=
  ∀ {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (a m w t q b : ℕ) (x : ℕ → ℕ),
    0 < m → 0 < t → 0 < w → 0 < q → q*2^w < radix P n →
    a+t*m ≤ b → b+(t+1)*m < radix P n →
    Base n s → ResRegs s a m w t q b → Digits s a m w t x →
    (∀ j < m, x j < 2^(t*w)) →
    ∃ u ≤ 100*(t+1)*(m+1), ∃ z, Exec P X Y tape cmd s u z ∧ Stable s z 32 ∧
      Frame s z b ((t+1)*m) ∧ Residues z b m w t q x

end XYSort.RAM.WT
end

-- Solutions.CountDown
section
namespace XYSort.RAM.Count
/-- Invariant I describes memory after processing all indices at least i.
Registers 0, 1, 9 and the parameter registers from 22 on are protected. -/
theorem exec_descend {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (src m : ℕ) (body : Cmd) (cost : ℕ)
    (I : ℕ → (ℕ → ℕ) → Prop)
    (one : s.reg 1 = 1) (zero : s.reg 9 = 0)
    (start : s.reg src = m) (fit : m < radix P n) (init : I m s.mem)
    (step : ∀ i < m, ∀ (a : Data) (w : ℕ → Fin (radix P n)),
      a.reg 2 = i → (∀ j, j < 2 ∨ j = 9 ∨ 21 < j → a.reg j = s.reg j) → I (i+1) a.mem →
      ∃ b, Exec P X Y w body a cost b ∧ b.reg 2 = i ∧
        (∀ j, j < 2 ∨ j = 9 ∨ 21 < j → b.reg j = a.reg j) ∧ I i b.mem) :
    ∃ z, Exec P X Y tape (descend src body) s ((cost+3)*m+3) z ∧
      (∀ j, j < 2 ∨ j = 9 ∨ 21 < j → z.reg j = s.reg j) ∧ I 0 z.mem := by
  let loop := Cmd.whileLE 1 2 (.seq (.bin 2 .sub 2 1) body)
  have go (i : ℕ) (hi : i ≤ m) (a : Data) (w : ℕ → Fin (radix P n))
      (atI : a.reg 2 = i) (keep : ∀ j, j < 2 ∨ j = 9 ∨ 21 < j → a.reg j = s.reg j)
      (inv : I i a.mem) :
      ∃ z, Exec P X Y w loop a ((cost+3)*i+2) z ∧
        (∀ j, j < 2 ∨ j = 9 ∨ 21 < j → z.reg j = s.reg j) ∧ I 0 z.mem := by
    have one' := (keep 1 (by decide)).trans one
    induction i generalizing a w with
    | zero => exact ⟨a,.whileFalse (by omega),keep,inv⟩
    | succ i ih =>
      let b := a.write (radix P n) 2 (a.reg 2 + radix P n - a.reg 1)
      have dec : Exec P X Y (dropTape w 1) (.bin 2 .sub 2 1) a 1 b := .prim _
      have bi : b.reg 2 = i := by
        change (a.reg 2 + radix P n - a.reg 1) % radix P n = _
        rw [show a.reg 2 + radix P n - a.reg 1 = radix P n + i by omega,
          Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
      have bk (j) (hj : j < 2 ∨ j = 9 ∨ 21 < j) : b.reg j = s.reg j :=
        (show b.reg j = a.reg j from if_neg (by omega)).trans (keep j hj)
      obtain ⟨c,run,ci,ck,cinv⟩ := step i hi b (dropTape (dropTape w 1) 1) bi bk inv
      have cs (j) (hj : j < 2 ∨ j = 9 ∨ 21 < j) : c.reg j = s.reg j :=
        (ck j hj).trans (bk j hj)
      obtain ⟨z,rest,zk,zinv⟩ := ih (by omega) c (dropTape w (1+(1+cost)+1))
        ci cs cinv ((cs 1 (by decide)).trans one)
      refine ⟨z,?_,zk,zinv⟩
      rw [show (cost+3)*(i+1)+2 = 1+(1+cost)+1+((cost+3)*i+2) by rw [Nat.mul_succ]; omega]
      exact .whileTrue (by omega) (.seq dec run) rest
  let a := s.write (radix P n) 2 (s.reg src + s.reg 9)
  have first : Exec P X Y tape (.bin 2 .add src 9) s 1 a := .prim _
  have ai : a.reg 2 = m := by simp [a,Data.write,start,zero,Nat.mod_eq_of_lt fit]
  obtain ⟨z,hz,post⟩ := go m le_rfl a (dropTape tape 1) ai
    (fun _ _ => if_neg (by omega)) init
  rw [show (cost+3)*m+3 = 1+((cost+3)*m+2) by omega]
  exact ⟨z,.seq first hz,post⟩

end XYSort.RAM.Count
end

-- Solutions.ResidueMachine
section
namespace XYSort.RAM.WT
open MS Carry
variable {n a m w t q b : ℕ}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
private theorem res_keep {v : Data} (h : Stable s v 21) (regs : ResRegs s a m w t q b) :
    ResRegs v a m w t q b := by
  unfold ResRegs
  rw [h 22 (by decide),h 23 (by decide),h 24 (by decide),h 25 (by decide),
    h 26 (by decide),h 27 (by decide)]
  exact regs

private theorem res_clear (base : Base n s) (regs : ResRegs s a m w t q b)
    (fit : b+(t+1)*m < radix P n) :
    ∃ z, Exec P X Y tape (Count.descend 24 (straight resClearBody)) s ((4+3)*m+3) z ∧
      Stable s z 21 ∧ Frame s z b ((t+1)*m) ∧ ∀ j < m, z.mem (b+t*m+j) = 0 := by
  let I (i : ℕ) (mem : ℕ → ℕ) :=
    (∀ j, j < b ∨ b+(t+1)*m ≤ j → mem j = s.mem j) ∧
    (∀ j < m, i ≤ j → mem (b+t*m+j) = 0)
  have init : I m s.mem := ⟨fun _ _ => rfl,fun j hj h => by omega⟩
  rw [Nat.succ_mul] at fit
  have step (i : ℕ) (hi : i < m) (v : Data) (u : ℕ → Fin (radix P n))
      (vi : v.reg 2 = i) (keep : Stable s v 21) (inv : I (i+1) v.mem) :
      ∃ z, Exec P X Y u (straight resClearBody) v 4 z ∧ z.reg 2 = i ∧
        Stable v z 21 ∧ I i z.mem := by
    obtain ⟨_,rb,rm,_,_,rt⟩ := res_keep s keep regs
    have zero := (keep 9 (by decide)).trans base.2.2
    have f1 : t*m < radix P n := by omega
    have f2 : b+t*m < radix P n := by omega
    have f3 : b+t*m+i < radix P n := by omega
    refine ⟨_,straight_exec P X Y resClearBody u v,vi,?_,?_⟩
    · intro j hj
      simp only [resClearBody,calculate,Prim.eval,Data.store,Data.write,
        show j ≠ 3 by omega,if_false]
    · simp (config := {decide := true}) only [I,resClearBody,calculate,Prim.eval,Data.store,
        Data.write,Op.eval,if_false,if_true,rb,rm,rt,vi,zero,Nat.mod_eq_of_lt f1,
        Nat.mod_eq_of_lt f2,Nat.mod_eq_of_lt f3]
      constructor
      · intro j hj
        have out := inv.1 j hj
        rw [Nat.succ_mul] at hj
        rw [if_neg (by omega),out]
      · intro j hj hij
        by_cases eq : i = j
        · rw [if_pos (by omega)]
        · rw [if_neg (by omega),inv.2 _ hj (by omega)]
  obtain ⟨z,run,keep,frame,zeros⟩ := Count.exec_descend P X Y tape s 24 m
    (straight resClearBody) 4 I base.2.1 base.2.2 regs.2.2.1 (by omega) init step
  exact ⟨z,run,keep,frame,fun j hj => zeros j hj (Nat.zero_le _)⟩

set_option maxHeartbeats 500000 in
private theorem res_append (i k x : ℕ) (regs : ResRegs s a m w t q b) (idx : s.reg 2 = i)
    (digit : s.mem (a+i) = block w k x) (old : s.mem (b+i+m) = stored w q x (k+1))
    (hq : 0 < q) (prod : q*2^w < radix P n)
    (fa : a+i < radix P n) (fb : b+i+m < radix P n) :
    ∃ z, Exec P X Y tape (straight resBody) s 9 z ∧ z.reg 2 = i ∧ Stable s z 21 ∧
      ∀ j, z.mem j = if j = b+i then stored w q x k else s.mem j := by
  obtain ⟨ra,rb,rm,rw',rq,_⟩ := regs
  have fw := Nat.two_pow_pos w
  have fq := (Nat.le_mul_of_pos_right q fw).trans_lt prod
  have fr : stored w q x (k+1) < q := Nat.mod_lt _ hq
  have hd : block w k x < 2^w := Nat.mod_lt _ fw
  have fu := Nat.mul_le_mul_right (2^w) (show stored w q x (k+1)+1 ≤ q from fr)
  rw [Nat.succ_mul] at fu
  have f0 : b+i < radix P n := by omega
  have f1 : block w k x < radix P n := by omega
  have f2 : stored w q x (k+1) < radix P n := by omega
  have f3 : stored w q x (k+1)*2^w < radix P n := by omega
  have f4 : stored w q x (k+1)*2^w + block w k x < radix P n := by omega
  have f5 : stored w q x k < radix P n := (Nat.mod_lt _ hq).trans fq
  refine ⟨_,straight_exec P X Y resBody tape s,idx,?_,?_⟩
  · intro j hj
    simp only [resBody,calculate,Prim.eval,Data.store,Data.write,
      show j ≠ 3 by omega,show j ≠ 4 by omega,show j ≠ 5 by omega,if_false]
  · intro j
    simp (config := {decide := true}) only [resBody,calculate,Prim.eval,Data.store,
      Data.write,Op.eval,if_false,if_true,ra,rb,rm,rw',rq,idx,digit,old,Nat.mod_eq_of_lt fa,
      Nat.mod_eq_of_lt fb,Nat.mod_eq_of_lt f0,Nat.mod_eq_of_lt f1,Nat.mod_eq_of_lt f2,
      Nat.mod_eq_of_lt f3,Nat.mod_eq_of_lt f4,stored_succ,Nat.mod_eq_of_lt f5]

private theorem res_unique {k j l h : ℕ} (hj : j < m) (hh : h < m)
    (e : k*m+j = l*m+h) : k = l ∧ j = h := by
  have eq : k = l := by
    rcases lt_trichotomy k l with lt | eq | gt
    · have low := Nat.mul_le_mul_right m (show k+1 ≤ l from lt)
      rw [Nat.succ_mul] at low
      omega
    · exact eq
    · have low := Nat.mul_le_mul_right m (show l+1 ≤ k from gt)
      rw [Nat.succ_mul] at low
      omega
  subst l
  exact ⟨rfl,by omega⟩

theorem res_correct : ResSpec resCmd := by
  intro n P X Y tape s a m w t q b x hm _ _ hq prod sep fit base regs digits hx
  obtain ⟨z,clear,zk,zf,zeros⟩ := res_clear P X Y tape s base regs fit
  rw [Nat.succ_mul] at fit
  let d := z.write (radix P n) 3 (z.reg 27 * z.reg 24)
  have setup : Exec P X Y (dropTape tape ((4+3)*m+3)) (.bin 3 .mul 27 24) z 1 d := .prim _
  have dk : Stable s d 21 := fun j hj =>
    (show d.reg j = z.reg j from if_neg (by omega)).trans (zk j hj)
  have start : d.reg 3 = t*m := by
    obtain ⟨_,_,rm,_,_,rt⟩ := res_keep s zk regs
    simp [d,Data.write,rt,rm,Nat.mod_eq_of_lt (show t*m < radix P n by omega)]
  let I (i : ℕ) (mem : ℕ → ℕ) :=
    (∀ u, u < b ∨ b+(t+1)*m ≤ u → mem u = s.mem u) ∧
    (∀ k ≤ t, ∀ j < m, i ≤ k*m+j → mem (b+k*m+j) = stored w q (x j) k)
  have init : I (t*m) d.mem := by
    refine ⟨zf,?_⟩
    intro k hk j hj h
    have eq : k = t := by
      by_contra he
      have low := Nat.mul_le_mul_right m (show k+1 ≤ t by omega)
      rw [Nat.succ_mul] at low
      omega
    subst k
    rw [stored_top (hx j hj) le_rfl q]
    exact zeros j hj
  have step (i : ℕ) (hi : i < t*m) (v : Data) (u : ℕ → Fin (radix P n))
      (vi : v.reg 2 = i) (keep : Stable d v 21) (inv : I (i+1) v.mem) :
      ∃ e, Exec P X Y u (straight resBody) v 9 e ∧ e.reg 2 = i ∧
        Stable v e 21 ∧ I i e.mem := by
    let k := i/m
    let j := i%m
    have hk : k < t := (Nat.div_lt_iff_lt_mul hm).mpr hi
    have hj : j < m := Nat.mod_lt _ hm
    have decomp : k*m+j = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod i m
    have digit : v.mem (a+i) = block w k (x j) := by
      rw [inv.1 _ (by omega),← decomp,← Nat.add_assoc,digits k hk j hj]
    have old : v.mem (b+i+m) = stored w q (x j) (k+1) := by
      have next := inv.2 (k+1) hk j hj
      rw [Nat.succ_mul] at next
      rw [show b+i+m = b+(k*m+m)+j by omega,next (by omega)]
    have vk : Stable s v 21 := fun l hl => (keep l hl).trans (dk l hl)
    obtain ⟨e,run,ei,ek,write⟩ := res_append P X Y u v i k (x j) (res_keep s vk regs) vi
      digit old hq prod (by omega) (by omega)
    refine ⟨e,run,ei,ek,?_,?_⟩
    · intro l hl
      have out := inv.1 l hl
      rw [Nat.succ_mul] at hl
      rw [write,if_neg (by omega),out]
    · intro l hl r hr h
      rw [write]
      by_cases eq : l*m+r = i
      · obtain ⟨rfl,rfl⟩ := res_unique hj hr (decomp.trans eq.symm)
        rw [if_pos (by omega)]
      · rw [if_neg (by omega),inv.2 l hl r hr (by omega)]
  obtain ⟨e,run,ek,ef,table⟩ := Count.exec_descend P X Y
    (dropTape (dropTape tape ((4+3)*m+3)) 1) d 3 (t*m) (straight resBody) 9 I
    ((dk 1 (by decide)).trans base.2.1) ((dk 9 (by decide)).trans base.2.2)
    start (by omega) init step
  refine ⟨(4+3)*m+3+(1+((9+3)*(t*m)+3)),?_,e,.seq clear (.seq setup run),?_,ef,?_⟩
  · rw [Nat.mul_assoc 100, Nat.succ_mul t (m+1), Nat.mul_succ t m]
    omega
  · intro i hi
    exact (ek i (by omega)).trans (dk i (by omega))
  · exact fun k hk j hj => table k hk j hj (Nat.zero_le _)

end XYSort.RAM.WT
end

-- Solutions.InverseOrder
section
namespace XYSort.RAM.WT
open MS
theorem inv_correct : InvSpec invCmd := by
  intro n P X Y tape s a m r xs hm fitA fitR sep hb regs atids perm
  have len : xs.length = m := perm.length_eq.trans List.length_range
  have valid (j : ℕ) (hj : j < xs.length) : xs[j] < m :=
    List.mem_range.mp (perm.mem_iff.mp (List.getElem_mem hj))
  have nd := perm.nodup_iff.mpr List.nodup_range
  let I := fun (i : ℕ) (b : Data) => Stable s b 21 ∧ Frame s b r m ∧
    ∀ j (hj : j < xs.length), j < i → b.mem (r+xs[j]) = j
  have init : ∃ d, Exec P X Y tape (straight invSetup) s 2 d ∧ I 0 d ∧
      d.reg 2 = 0 ∧ d.reg 3 = 0+m-1 ∧ d.reg 1 = 1 := by
    have sub : (m+radix P n-1) % radix P n = m-1 := by
      rw [show m+radix P n-1 = radix P n+(m-1) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]
    refine ⟨_,straight_exec P X Y invSetup tape s,
      ⟨?_,fun _ _ => rfl,fun _ _ hj => (Nat.not_lt_zero _ hj).elim⟩,?_⟩
    · intro j hj
      simp only [invSetup,calculate,Prim.eval,Data.write,show j ≠ 2 by omega,
        show j ≠ 3 by omega,if_false]
    · simp (config := {decide := true}) only [invSetup,calculate,Prim.eval,
        Data.write,Op.eval,if_true,if_false,regs.2.1,hb.2.1,
        Nat.zero_mod,Nat.zero_add,sub,and_self]
  obtain ⟨d,hd,hI,d2,d3,d1⟩ := init
  have step (i : ℕ) (hi : i < m) (b : Data) (v : ℕ → Fin (radix P n))
      (b2 : b.reg 2 = 0+i) (b3 : b.reg 3 = 0+m-1) (b1 : b.reg 1 = 1)
      (inv : I i b) :
      ∃ t e, Exec P X Y v (straight invStep) b t e ∧ 4 ≤ t ∧ t ≤ 4 ∧
        e.reg 2 = 0+i ∧ e.reg 3 = 0+m-1 ∧ e.reg 1 = 1 ∧
        I (i+1) (e.write (radix P n) 2 (0+i+1)) := by
    obtain ⟨keep,fr,prev⟩ := inv
    have hh : i < xs.length := by omega
    have fi := valid i hh
    have b22 := (keep 22 (by decide)).trans regs.1
    have b29 := (keep 29 (by decide)).trans regs.2.2
    have found := (fr (a+i) (by unfold Apart at sep; omega)).trans (atids i hh)
    have fit1 : a+i < radix P n := by omega
    have fit2 : xs[i] < radix P n := by omega
    have fit3 : r+xs[i] < radix P n := by omega
    refine ⟨4,_,straight_exec P X Y invStep v b,le_rfl,le_rfl,b2,b3,b1,?_,?_,?_⟩
    · intro j hj
      simp only [invStep,calculate,Prim.eval,Data.write,Data.store,show j ≠ 2 by omega,
        show j ≠ 4 by omega,show j ≠ 5 by omega,show j ≠ 6 by omega,if_false,keep j hj]
    · intro j hj
      simp (config := {decide := true}) only [invStep,calculate,Prim.eval,Data.write,
        Data.store,Op.eval,if_true,if_false,b22,b29,b2,Nat.zero_add,Nat.mod_eq_of_lt fit1,
        found,Nat.mod_eq_of_lt fit2,Nat.mod_eq_of_lt fit3,show j ≠ r+xs[i] by omega,fr j hj]
    · intro j hj hji
      simp (config := {decide := true}) only [invStep,calculate,Prim.eval,Data.write,
        Data.store,Op.eval,if_true,if_false,b22,b29,b2,Nat.zero_add,Nat.mod_eq_of_lt fit1,
        found,Nat.mod_eq_of_lt fit2,Nat.mod_eq_of_lt fit3]
      by_cases he : j = i
      · subst j
        rw [if_pos rfl]
      · have hne : xs[j] ≠ xs[i] := fun h => he ((List.Nodup.getElem_inj_iff nd).mp h)
        rw [if_neg (by omega),prev j hj (by omega)]
  obtain ⟨t,z,loop,_,ct,_,_,_,sz,fz,ids⟩ :=
    exec_range_bounds P X Y (dropTape tape 2) d (straight invStep) I (fun _ => 4) (fun _ => 4)
      (cur := 2) (last := 3) (one := 1) (base := 0) (m := m)
      (by decide) (by decide) (by omega) (by omega) d2 d3 d1 hI step
  rw [rangeCost_const] at ct
  refine ⟨2+t,by omega,z,.seq hd loop,sz,fz,?_⟩
  exact fun j hj => ids j hj (by omega)

end XYSort.RAM.WT
end

-- Solutions.StableBins
section
namespace XYSort.RAM.Count
open Finset
variable (xs : List ℕ) (f : ℕ → ℕ) (K : ℕ)
theorem bins_succ :
    bins xs f (K+1) = bins xs f K ++ xs.filter (fun x => f x == K) := by
  simp [bins,List.range_succ]

theorem bins_length : (bins xs f K).length = ∑ j ∈ range K, hits xs f j := by
  induction K with
  | zero => simp [bins]
  | succ K ih => rw [bins_succ,List.length_append,ih,sum_range_succ]; rfl

/-- The first K buckets contain exactly the entries with key below K,
including every occurrence when the list has repeated entries. -/
theorem bins_perm_filter :
    (bins xs f K).Perm (xs.filter fun x => decide (f x < K)) := by
  induction K with
  | zero => simp [bins]
  | succ K ih =>
    rw [bins_succ]
    apply (ih.append_right _).trans
    have hp := List.filter_append_perm (fun x => decide (f x < K))
      (xs.filter fun x => decide (f x < K+1))
    have low : (fun x => decide (f x < K) && decide (f x < K+1)) =
        (fun x => decide (f x < K)) := by
      funext x
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      omega
    have eq : (fun x => !decide (f x < K) && decide (f x < K+1)) =
        (fun x => f x == K) := by
      funext x
      apply Bool.eq_iff_iff.mpr
      simp
      omega
    simpa only [List.filter_filter, low, eq] using hp

private theorem filter_at_pos (i : Fin xs.length) :
    (xs.filter (fun x => f x == f xs[i]))[hits (xs.take i.val) f (f xs[i])]? =
      some xs[i] := by
  let p := fun x => f x == f xs[i]
  have h : xs.filter p = (xs.take i.val).filter p ++ xs[i] :: (xs.drop (i.val+1)).filter p := by
    calc
      _ = (xs.take i.val ++ xs.drop i.val).filter p := by rw [List.take_append_drop]
      _ = _ := by
        rw [List.filter_append,List.drop_eq_getElem_cons i.isLt,List.filter_cons_of_pos]
        all_goals simp [p]
  change (xs.filter p)[((xs.take i.val).filter p).length]? = _
  rw [h,List.getElem?_append_right le_rfl,Nat.sub_self]
  rfl

theorem bins_get (i : Fin xs.length) (hi : f xs[i] < K) :
    (bins xs f K)[pos xs f i]? = some xs[i] := by
  induction K,hi using Nat.le_induction with
  | base =>
    rw [bins_succ,pos,← bins_length,List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]
    exact filter_at_pos xs f i
  | succ K _ ih =>
    rw [bins_succ,List.getElem?_append_left (List.getElem?_eq_some_iff.mp ih).choose]
    exact ih

/-- Offsets within a fixed bucket increase strictly with the input index. -/
theorem pos_lt_of_key_eq {i j : Fin xs.length} (h : i < j) (eq : f xs[i] = f xs[j]) :
    pos xs f i < pos xs f j := by
  have sub : (xs.take (i.val+1)).Sublist (xs.take j.val) := List.take_sublist_take_left h
  have le := (sub.filter (fun x => f x == f xs[i])).length_le
  rw [List.take_succ_eq_append_getElem i.isLt,List.filter_append,List.length_append,
    List.filter_cons_of_pos (by simp),List.filter_nil,List.length_cons,List.length_nil] at le
  rw [pos,pos,← eq]
  exact Nat.add_lt_add_left le _

/-- A stable scatter is a permutation with one distinct output address per
input occurrence. The offset is the number of lower keys plus the number
of earlier occurrences of the same key. -/
theorem bins_spec (hf : ∀ x ∈ xs, f x < K) :
    let ys := bins xs f K
    (∑ j ∈ range K, hits xs f j) = xs.length ∧ ys.Perm xs ∧
    Function.Injective (pos xs f) ∧
    ∀ i, ∃ h : pos xs f i < ys.length, ys[pos xs f i] = xs[i] := by
  have perm := bins_perm_filter xs f K
  rw [List.filter_eq_self.mpr (fun x hx => decide_eq_true (hf x hx))] at perm
  have get (i : Fin xs.length) := bins_get xs f K i (hf _ (List.getElem_mem i.isLt))
  refine ⟨(bins_length xs f K).symm.trans perm.length_eq,perm,?_,
    fun i => List.getElem?_eq_some_iff.mp (get i)⟩
  intro i j he
  have same : xs[i] = xs[j] := by
    have h := get i
    rw [he,get j] at h
    exact (Option.some.inj h).symm
  rcases lt_trichotomy i j with h|h|h
  · exact ((pos_lt_of_key_eq xs f h (congrArg f same)).ne he).elim
  · exact h
  · exact ((pos_lt_of_key_eq xs f h (congrArg f same.symm)).ne he.symm).elim

end XYSort.RAM.Count
end

-- Solutions.RadixOrder
section
namespace XYSort.RAM.Count
/-- A stable bucket pass gives the new digit priority, preserving the
previous order relation between entries with equal digits. -/
theorem bins_lex (xs : List ℕ) (f : ℕ → ℕ) (K : ℕ) {R : ℕ → ℕ → Prop}
    (h : xs.Pairwise R) :
    (bins xs f K).Pairwise (fun x y => f x < f y ∨ f x = f y ∧ R x y) := by
  induction K with
  | zero => simp [bins]
  | succ K ih =>
    rw [bins_succ,List.pairwise_append]
    refine ⟨ih,List.pairwise_filter.mpr ?_,?_⟩
    · apply h.imp
      intro x y hxy hx hy
      exact .inr ⟨(beq_iff_eq.mp hx).trans (beq_iff_eq.mp hy).symm,hxy⟩
    · intro x hx y hy
      have hx' := (bins_perm_filter xs f K).mem_iff.mp hx
      have hl : f x < K := of_decide_eq_true (List.mem_filter.mp hx').2
      have he : f y = K := beq_iff_eq.mp (List.mem_filter.mp hy).2
      exact .inl (he.symm ▸ hl)

end XYSort.RAM.Count
end

-- Solutions.SuffixOrder
section
namespace XYSort.RAM.WT
open Carry
theorem ordered_zero (m w : ℕ) (x : ℕ → ℕ) : Ordered w 0 x (List.range m) := by
  apply List.pairwise_lt_range.imp
  intro i j hij
  exact Or.inr ⟨by simp [suffix,Nat.mod_one],hij⟩

theorem ordered_next (xs : List ℕ) (x : ℕ → ℕ) (w k : ℕ) (h : Ordered w k x xs) :
    Ordered w (k+1) x (Count.bins xs (Count.digit (fun i => block w k (x i)) 1 (2^w)) (2^w)) := by
  apply (Count.bins_lex xs _ _ h).imp
  intro i j hij
  have hd (i : ℕ) :
      Count.digit (fun z => block w k (x z)) 1 (2^w) i = segment (k*w) w (x i) := by
    simp [Count.digit,block,XYSort.Carry.segment]
  rw [hd i,hd j] at hij
  rw [Nat.succ_mul, suffix_extend, suffix_extend]
  have lex := lex_digits (suffix_lt (k*w) (x i)) (suffix_lt (k*w) (x j))
    (segment (k*w) w (x i)) (segment (k*w) w (x j))
  rcases hij with lt|⟨eq,lt|⟨leq,ij⟩⟩
  · exact .inl (lex.mpr (.inl lt))
  · exact .inl (lex.mpr (.inr ⟨eq,lt⟩))
  · exact .inr ⟨by rw [eq,leq],ij⟩

end XYSort.RAM.WT
end

-- Solutions.CountPrefix
section
namespace XYSort.RAM.Count
open Finset MS
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data)
private theorem setup_ok {D K src : ℕ}
    (hs : src = 9 ∨ src = 28) (h1 : s.reg 1 = 1) (h9 : s.reg 9 = 0)
    (hD : s.reg 23 = D) (hK : s.reg 25 = K) (hp : 0 < K)
    (fit : D+K < radix P n) (start : s.reg src < radix P n) :
    ∃ z, Exec P X Y tape (straight (scanSetup src)) s 4 z ∧
      z.mem = s.mem ∧ Stable s z 21 ∧ z.reg 2 = D ∧ z.reg 3 = D+K-1 ∧
      z.reg 4 = s.reg src := by
  have fd : D < radix P n := by omega
  have dec : (D+K+radix P n-1) % radix P n = D+K-1 := by
    rw [show D+K+radix P n-1 = radix P n+(D+K-1) by omega,Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨_,straight_exec P X Y (scanSetup src) tape s,rfl,?_,?_⟩
  · intro j hj
    simp only [scanSetup,calculate,Prim.eval,Data.write,show j ≠ 2 by omega,
      show j ≠ 3 by omega,show j ≠ 4 by omega,if_false]
  · simp (config := {decide := true}) only [scanSetup,calculate,Prim.eval,Data.write,Op.eval,
      show src ≠ 2 by omega,show src ≠ 3 by omega,if_false,if_true,h1,h9,hD,hK,
      add_zero,Nat.mod_eq_of_lt fd,Nat.mod_eq_of_lt fit,dec,Nat.mod_eq_of_lt start,and_self]

private theorem scan_ok {D K src cost : ℕ} {body : Cmd} (f : ℕ → ℕ)
    (hs : src = 9 ∨ src = 28) (base : Base n s)
    (hD : s.reg 23 = D) (hK : s.reg 25 = K) (hp : 0 < K)
    (fit : D+K < radix P n) (start : s.reg src < radix P n) (hinit : s.reg src = f 0)
    (step : ∀ i < K, ∀ (b : Data) (w : ℕ → Fin (radix P n)),
      b.reg 2 = D+i → b.reg 4 = f i → b.mem (D+i) = s.mem (D+i) →
      ∃ z, Exec P X Y w body b cost z ∧ Stable b z 21 ∧
        z.reg 2 = b.reg 2 ∧ z.reg 3 = b.reg 3 ∧ z.reg 4 = f (i+1) ∧
        ∀ j, z.mem j = if j = D+i then f i else b.mem j) :
    ∃ z, Exec P X Y tape (scanCmd src body) s (4+((cost+3)*K+2)) z ∧
      Stable s z 21 ∧ Frame s z D K ∧ Table z D K f := by
  obtain ⟨a,setup,am,stable,a2,a3,a4⟩ :=
    setup_ok P X Y tape s hs base.2.1 base.2.2 hD hK hp fit start
  let I (i : ℕ) (b : Data) :=
    Stable s b 21 ∧ b.reg 4 = f i ∧ Frame s b D i ∧ Table b D i f
  have init : I 0 a := ⟨stable,a4.trans hinit,fun _ _ => congrFun am _,fun _ h => by omega⟩
  have next (i : ℕ) (hi : i < K) (b : Data) (w : ℕ → Fin (radix P n))
      (b2 : b.reg 2 = D+i) (b3 : b.reg 3 = D+K-1) (b1 : b.reg 1 = 1) (inv : I i b) :
      ∃ z, Exec P X Y w body b cost z ∧
        z.reg 2 = D+i ∧ z.reg 3 = D+K-1 ∧ z.reg 1 = 1 ∧
        I (i+1) (z.write (radix P n) 2 (D+i+1)) := by
    obtain ⟨bst,b4,bfr,bt⟩ := inv
    obtain ⟨z,run,zst,z2,z3,z4,zm⟩ := step i hi b w b2 b4 (bfr _ (Or.inr le_rfl))
    refine ⟨z,run,z2.trans b2,z3.trans b3,(zst 1 (by decide)).trans b1,?_,z4,?_,?_⟩
    · intro j hj
      simp only [Data.write,if_neg (show j ≠ 2 by omega)]
      exact (zst j hj).trans (bst j hj)
    · intro j hj
      change z.mem j = s.mem j
      rw [zm,if_neg (by omega),bfr _ (by omega)]
    · intro j hj
      change z.mem (D+j) = f j
      rw [zm]
      by_cases he : j = i
      · subst j; rw [if_pos rfl]
      · rw [if_neg (by omega),bt j (by omega)]
  obtain ⟨z,run,_,_,_,sz,_,fr,tab⟩ :=
    exec_range P X Y (dropTape tape 4) a body I cost (cur := 2) (last := 3)
      (one := 1) (base := D) (m := K) (by decide) (by decide) (by omega) fit
      a2 a3 ((stable 1 (by decide)).trans base.2.1) init next
  exact ⟨z,.seq setup run,sz,fr,tab⟩

theorem clear_correct : ClearSpec clearCmd := by
  intro n P X Y tape s d K fit hp base hd hk
  have start : s.reg 9 < radix P n := by rw [base.2.2]; exact radix_pos P n
  obtain ⟨z,run,ok⟩ := scan_ok P X Y tape s (src := 9) (cost := 1) (body := .store 2 4)
    (fun _ => 0) (by decide) base hd hk hp fit start base.2.2 (by
      intro i _ b w b2 b4 _
      refine ⟨_,.prim (.store 2 4),fun _ _ => rfl,rfl,rfl,b4,?_⟩
      intro j
      simp only [Prim.eval,Data.store,b2,b4])
  exact ⟨_,by omega,z,run,ok⟩

theorem prefix_correct : PrefixSpec prefixCmd := by
  intro n P X Y tape s d K b m c fit space hp base hd hk hb tab total
  let f (i : ℕ) := b + ∑ j ∈ range i, c j
  have start : s.reg 28 < radix P n := by omega
  have step (i : ℕ) (hi : i < K) (r : Data) (w : ℕ → Fin (radix P n))
      (r2 : r.reg 2 = d+i) (r4 : r.reg 4 = f i) (before : r.mem (d+i) = s.mem (d+i)) :
      ∃ z, Exec P X Y w (straight prefixBody) r 3 z ∧ Stable r z 21 ∧
        z.reg 2 = r.reg 2 ∧ z.reg 3 = r.reg 3 ∧ z.reg 4 = f (i+1) ∧
        ∀ j, z.mem j = if j = d+i then f i else r.mem j := by
    have eq : f (i+1) = f i + c i := by simp only [f,sum_range_succ,Nat.add_assoc]
    have bound : f (i+1) ≤ b+m := by
      unfold f
      rw [← total]
      exact Nat.add_le_add_left (sum_le_sum_of_subset (range_mono hi)) _
    have cf : c i < radix P n := by omega
    have sf : f i + c i < radix P n := by omega
    refine ⟨_,straight_exec P X Y prefixBody w r,?_,rfl,rfl,?_,?_⟩
    · intro j hj
      simp only [prefixBody,calculate,Prim.eval,Data.write,Data.store,show j ≠ 4 by omega,
        show j ≠ 5 by omega,if_false]
    · simp (config := {decide := true}) only [prefixBody,calculate,Prim.eval,Data.write,
        Data.store,Op.eval,if_false,if_true,r2,r4,before,tab i hi,Nat.mod_eq_of_lt cf,
        Nat.mod_eq_of_lt sf,eq]
    · intro j
      simp (config := {decide := true}) only [prefixBody,calculate,Prim.eval,Data.write,
        Data.store,if_false,r2,r4]
  obtain ⟨z,run,ok⟩ := scan_ok P X Y tape s f (by decide) base hd hk hp fit start
    (by simp [f,hb]) step
  exact ⟨_,by omega,z,run,ok⟩

end XYSort.RAM.Count
end

-- Solutions.CountArray
section
namespace XYSort.RAM.Count
set_option maxHeartbeats 500000 in
private theorem bump {n a d m K e w b i x : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (k : ℕ → ℕ)
    (regs : Regs s a d m K e w b) (one : s.reg 1 = 1) (idx : s.reg 2 = i)
    (key : s.mem (e+x) = k x) (id : s.mem (a+i) = x)
    (ha : a+i < radix P n) (hd : d+K < radix P n) (pos : 0 < K)
    (he : e+x < radix P n) (hk : k x < radix P n)
    (fit : s.mem (d+digit k w K x)+1 < radix P n) :
    ∃ z, Exec P X Y tape (straight countBody) s 10 z ∧ z.reg 2 = i ∧
      MS.Stable s z 21 ∧ ∀ j, z.mem j =
        if j = d+digit k w K x then s.mem (d+digit k w K x)+1 else s.mem j := by
  obtain ⟨ra,rd,_,rK,re,rw',_⟩ := regs
  have hx : x < radix P n := by omega
  have hdiv : k x / w < radix P n := (Nat.div_le_self _ _).trans_lt hk
  have lb : digit k w K x < K := Nat.mod_lt _ pos
  have hb : digit k w K x < radix P n := by omega
  have hb' : d+digit k w K x < radix P n := by omega
  have hc : s.mem (d+digit k w K x) < radix P n := by omega
  refine ⟨_,straight_exec P X Y countBody tape s,?_,?_,?_⟩
  · exact idx
  · intro j hj
    simp only [countBody,calculate,Prim.eval,Data.store,Data.write,
      show j ≠ 3 by omega,show j ≠ 4 by omega,if_false]
  · intro j
    unfold digit at hb hb' hc fit ⊢
    simp (config := {decide := true}) only [countBody,calculate,Prim.eval,Data.store,Data.write,
      Op.eval,if_false,if_true,ra,rd,rK,re,rw',idx,one,key,id,Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt he,Nat.mod_eq_of_lt hk,Nat.mod_eq_of_lt hdiv,
      Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hb',Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt fit]

/-- After visiting the suffix beginning at i, each counter equals the
number of hits in that suffix. No register above 21 is changed. -/
theorem count_correct : CountSpec countCmd := by
  intro n P X Y tape s a d K e w b k xs ha hd pos _ _ sep bounds base regs ids keys zeros
  let f := digit k w K
  let I (i : ℕ) (mem : ℕ → ℕ) :=
    (∀ j, j < d ∨ d+K ≤ j → mem j = s.mem j) ∧
    (∀ r < K, mem (d+r) = hits (xs.drop i) f r)
  have init : I xs.length s.mem := by
    refine ⟨fun _ _ => rfl,fun r hr => ?_⟩
    simpa [hits] using zeros r hr
  have step (i : ℕ) (hi : i < xs.length) (v : Data) (u : ℕ → Fin (radix P n))
      (vi : v.reg 2 = i) (keep : MS.Stable s v 21) (inv : I (i+1) v.mem) :
      ∃ z, Exec P X Y u (straight countBody) v 10 z ∧ z.reg 2 = i ∧
        MS.Stable v z 21 ∧ I i z.mem := by
    have hv : Regs v a d xs.length K e w b := by
      unfold Regs
      rw [keep 22 (by decide),keep 23 (by decide),keep 24 (by decide),
        keep 25 (by decide),keep 26 (by decide),keep 27 (by decide),keep 28 (by decide)]
      exact regs
    have mem : xs[i] ∈ xs := List.getElem_mem hi
    obtain ⟨he,hk,out⟩ := bounds xs[i] mem
    have key := (inv.1 (e+xs[i]) out).trans (keys xs[i] mem)
    have id := (inv.1 (a+i) (by unfold MS.Apart at sep; omega)).trans (ids i hi)
    have digit_lt : f xs[i] < K := Nat.mod_lt _ pos
    have fit : v.mem (d+f xs[i])+1 < radix P n := by
      rw [inv.2 _ digit_lt]
      have len : hits (xs.drop (i+1)) f (f xs[i]) ≤ (xs.drop (i+1)).length :=
        List.length_filter_le _ _
      rw [List.length_drop] at len
      omega
    obtain ⟨z,run,zi,zk,write⟩ := bump P X Y u v k hv
      ((keep 1 (by decide)).trans base.2.1) vi key id (by omega) hd pos he hk fit
    change ∀ j, z.mem j = if j = d+f xs[i] then v.mem (d+f xs[i])+1 else v.mem j at write
    refine ⟨z,run,zi,zk,?_,?_⟩
    · intro j hj
      rw [write,if_neg (by omega),inv.1 _ hj]
    · intro r hr
      rw [write,List.drop_eq_getElem_cons hi]
      by_cases eq : f xs[i] = r
      · rw [eq,if_pos rfl,inv.2 r hr]
        simp only [hits,List.filter_cons,beq_iff_eq,eq,if_true,List.length_cons]
      · rw [if_neg (by omega),inv.2 r hr]
        simp only [hits,List.filter_cons,beq_iff_eq,eq,if_false]
  obtain ⟨z,run,keep,frame,table⟩ := exec_descend P X Y tape s 24 xs.length
    (straight countBody) 10 I base.2.1 base.2.2 regs.2.2.1 (by omega) init step
  refine ⟨(10+3)*xs.length+3,by omega,z,run,keep,frame,?_⟩
  simpa only [List.drop_zero,Table] using table

end XYSort.RAM.Count
end

-- Solutions.Scatter
section
namespace XYSort.RAM.Count
open Finset MS
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data)
private theorem scatter_setup {a m : ℕ} (hp : 0 < m) (fit : a+m < radix P n)
    (h1 : s.reg 1 = 1) (h9 : s.reg 9 = 0) (h22 : s.reg 22 = a) (h24 : s.reg 24 = m) :
    ∃ z, Exec P X Y tape (straight scatterSetup) s 3 z ∧ z.mem = s.mem ∧
      Stable s z 21 ∧ z.reg 2 = a ∧ z.reg 3 = a+m-1 := by
  have fa : a < radix P n := by omega
  have dec : (a+m+radix P n-1) % radix P n = a+m-1 := by
    rw [show a+m+radix P n-1 = radix P n+(a+m-1) by omega,Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨_,straight_exec P X Y scatterSetup tape s,rfl,?_,?_⟩
  · intro j hj
    simp only [scatterSetup,calculate,Prim.eval,Data.write,show j ≠ 2 by omega,
      show j ≠ 3 by omega,if_false]
  · simp (config := {decide := true}) only [scatterSetup,calculate,Prim.eval,Data.write,
      Op.eval,if_false,if_true,h1,h9,h22,h24,add_zero,Nat.mod_eq_of_lt fa,
      Nat.mod_eq_of_lt fit,dec,and_self]

private theorem scatter_step {d K e w x out : ℕ} {k : ℕ → ℕ}
    (h1 : s.reg 1 = 1) (h23 : s.reg 23 = d) (h25 : s.reg 25 = K)
    (h26 : s.reg 26 = e) (h27 : s.reg 27 = w)
    (read : s.mem (s.reg 2) = x) (key : s.mem (e+x) = k x)
    (ptr : s.mem (d+digit k w K x) = out)
    (fit : d+K < radix P n) (hk : 0 < K) (fx : e+x < radix P n)
    (fk : k x < radix P n) (fo : out+1 < radix P n) :
    ∃ z, Exec P X Y tape (straight scatterBody) s 10 z ∧
      (∀ j, j < 4 ∨ 6 < j → z.reg j = s.reg j) ∧
      ∀ p, z.mem p = if p = d+digit k w K x then out+1 else
        if p = out then x else s.mem p := by
  have xx : x < radix P n := by omega
  have div := (Nat.div_le_self (k x) w).trans_lt fk
  have idx : digit k w K x < K := Nat.mod_lt _ hk
  have fd : d+digit k w K x < radix P n := by omega
  have fi : digit k w K x < radix P n := by omega
  have outFit : out < radix P n := by omega
  refine ⟨_,straight_exec P X Y scatterBody tape s,?_,?_⟩
  · intro j hj
    simp only [scatterBody,calculate,Prim.eval,Data.write,Data.store,
      show j ≠ 4 by omega,show j ≠ 5 by omega,show j ≠ 6 by omega,if_false]
  · intro p
    unfold digit at fd fi ptr ⊢
    simp (config := {decide := true}) only [scatterBody,calculate,Prim.eval,Data.write,
      Data.store,Op.eval,if_false,if_true,h1,h23,h25,h26,h27,read,key,ptr,
      Nat.mod_eq_of_lt xx,Nat.mod_eq_of_lt fx,Nat.mod_eq_of_lt fk,Nat.mod_eq_of_lt div,
      Nat.mod_eq_of_lt fi,Nat.mod_eq_of_lt fd,Nat.mod_eq_of_lt outFit,Nat.mod_eq_of_lt fo]

private theorem scatter_hits (xs : List ℕ) (f : ℕ → ℕ) {i : ℕ} (hi : i < xs.length) (j : ℕ) :
    hits (xs.take (i+1)) f j = hits (xs.take i) f j + if f xs[i] = j then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem hi]
  simp only [hits,List.filter_append,List.length_append]
  by_cases h : f xs[i] = j <;> simp [h]

private theorem scatter_done (z : Data) (b : ℕ) (f : ℕ → ℕ) (xs ys : List ℕ)
    (len : ys.length = xs.length) (inj : Function.Injective (pos xs f))
    (spec : ∀ i, ∃ h : pos xs f i < ys.length, ys[pos xs f i] = xs[i])
    (done : ∀ i : Fin xs.length, i.val < xs.length → z.mem (b+pos xs f i) = xs[i]) :
    At z b ys := by
  have valid (i : Fin xs.length) : pos xs f i < xs.length := by
    rw [← len]
    exact (spec i).choose
  let dst : Fin xs.length → Fin xs.length := fun i => ⟨pos xs f i,valid i⟩
  have inj' : Function.Injective dst := fun _ _ e => inj (congrArg Fin.val e)
  intro j hj
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective inj' ⟨j,by omega⟩
  have he : pos xs f i = j := congrArg Fin.val hi
  subst j
  exact (done i i.isLt).trans (spec i).choose_spec.symm

private def ScatterFrame (s z : Data) (d K b m : ℕ) :=
  ∀ p, (p < d ∨ d+K ≤ p) → (p < b ∨ b+m ≤ p) → z.mem p = s.mem p

private def ScatterInv (s : Data) (d K b : ℕ) (xs : List ℕ) (f : ℕ → ℕ) (i : ℕ) (u : Data) :=
  Stable s u 21 ∧ ScatterFrame s u d K b xs.length ∧
  Table u d K (fun j => b + (∑ t ∈ range j, hits xs f t) + hits (xs.take i) f j) ∧
  ∀ j : Fin xs.length, j.val < i → u.mem (b+pos xs f j) = xs[j]

private theorem scatter_update (u z : Data) (d K b : ℕ) (xs : List ℕ) (f : ℕ → ℕ)
    (i : ℕ) (hi : i < xs.length) (sep : Apart d K b xs.length)
    (lt : f xs[i] < K) (valid : ∀ j, pos xs f j < xs.length)
    (inj : Function.Injective (pos xs f)) (inv : ScatterInv s d K b xs f i u)
    (reg : ∀ j, j < 4 ∨ 6 < j → z.reg j = u.reg j)
    (mem : ∀ p, z.mem p = if p = d+f xs[i] then b+pos xs f ⟨i,hi⟩+1 else
        if p = b+pos xs f ⟨i,hi⟩ then xs[i] else u.mem p) (B a : ℕ) :
    ScatterInv s d K b xs f (i+1) (z.write B 2 (a+i+1)) := by
  obtain ⟨keep,frame,tab,done⟩ := inv
  unfold Apart at sep
  have good := valid ⟨i,hi⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj
    exact (show (z.write B 2 (a+i+1)).reg j = z.reg j from if_neg (by omega)).trans
      ((reg j (by omega)).trans (keep j hj))
  · intro p hp hq
    change z.mem p = s.mem p
    rw [mem,if_neg (by omega),if_neg (by omega),frame p hp hq]
  · intro j hj
    change z.mem (d+j) = _
    dsimp only
    rw [mem,scatter_hits xs f hi j]
    by_cases h : f xs[i] = j
    · subst j
      rw [if_pos rfl,if_pos rfl]
      simp only [pos,Nat.add_assoc]
      rfl
    · rw [if_neg (by omega),if_neg (by omega),tab j hj,if_neg h,add_zero]
  · intro j hj
    change z.mem (b+pos xs f j) = xs[j]
    have vj := valid j
    rw [mem,if_neg (by omega)]
    by_cases h : j = ⟨i,hi⟩
    · subst j
      rw [if_pos rfl]
      rfl
    · have ne := inj.ne h
      have ne' : j.val ≠ i := fun e => h (Fin.ext e)
      rw [if_neg (by omega),done j (by omega)]

theorem scatter_correct : ScatterSpec scatterCmd := by
  intro n P X Y tape s a d K e w b k xs ys ha hd hb hk _ _ sepD sepB sep keyFit
    base regs src keys f table len inj spec
  obtain ⟨_,h1,h9⟩ := base
  obtain ⟨h22,h23,h24,h25,h26,h27,_⟩ := regs
  by_cases empty : xs.length = 0
  · refine ⟨1,by omega,s,.ifTrue (by omega) .skip,fun _ _ => rfl,fun _ _ _ => rfl,?_⟩
    intro i hi
    omega
  have valid (j : Fin xs.length) : pos xs f j < xs.length :=
    (spec j).choose.trans_eq len
  obtain ⟨r,setup,rm,rs,r2,r3⟩ := scatter_setup P X Y (dropTape tape 1) s
    (by omega) ha h1 h9 h22 h24
  let I := ScatterInv s d K b xs f
  have init : I 0 r := by
    refine ⟨rs,fun p _ _ => congrFun rm p,?_,fun j hj => (Nat.not_lt_zero _ hj).elim⟩
    intro j hj
    rw [rm,table j hj]
    simp [hits]
  have step (i : ℕ) (hi : i < xs.length) (u : Data) (t : ℕ → Fin (radix P n))
      (u2 : u.reg 2 = a+i) (u3 : u.reg 3 = a+xs.length-1)
      (u1 : u.reg 1 = 1) (inv : I i u) :
      ∃ z, Exec P X Y t (straight scatterBody) u 10 z ∧
        z.reg 2 = a+i ∧ z.reg 3 = a+xs.length-1 ∧ z.reg 1 = 1 ∧
        I (i+1) (z.write (radix P n) 2 (a+i+1)) := by
    have stable := inv.1
    have frame := inv.2.1
    have tab := inv.2.2.1
    have lt : f xs[i] < K := Nat.mod_lt _ hk
    obtain ⟨fx,fk,kD,kB⟩ := keyFit xs[i] (List.getElem_mem hi)
    have read : u.mem (u.reg 2) = xs[i] := by
      unfold Apart at sepD sepB
      rw [u2,frame _ (by omega) (by omega),src i hi]
    have key : u.mem (e+xs[i]) = k xs[i] :=
      (frame _ kD kB).trans (keys _ (List.getElem_mem hi))
    have ptr : u.mem (d+f xs[i]) = b+pos xs f ⟨i,hi⟩ := by
      rw [tab _ lt]
      dsimp only [pos]
      rw [Nat.add_assoc]
      rfl
    have fo : b+pos xs f ⟨i,hi⟩+1 < radix P n := by
      have := valid ⟨i,hi⟩
      omega
    obtain ⟨z,hz,keep,mem⟩ := scatter_step P X Y t u u1
      ((stable 23 (by decide)).trans h23) ((stable 25 (by decide)).trans h25)
      ((stable 26 (by decide)).trans h26) ((stable 27 (by decide)).trans h27)
      read key ptr hd hk fx fk fo
    exact ⟨z,hz,(keep _ (by decide)).trans u2,(keep _ (by decide)).trans u3,
      (keep _ (by decide)).trans u1,
      scatter_update s u z d K b xs f i hi sep lt valid inj inv keep mem _ _⟩
  obtain ⟨z,loop,_,_,_,stable,frame,_,done⟩ :=
    exec_range P X Y (dropTape (dropTape tape 1) 3) r (straight scatterBody) I 10
      (cur := 2) (last := 3) (one := 1) (base := a) (m := xs.length)
      (by decide) (by decide) (by omega) ha r2 r3 ((rs 1 (by decide)).trans h1) init step
  exact ⟨1+(3+((10+3)*xs.length+2))+1,by omega,z,.ifFalse (by omega) (.seq setup loop),
    stable,frame,scatter_done z b f xs ys len inj spec done⟩

end XYSort.RAM.Count
end

-- Solutions.CountPass
section
namespace XYSort.RAM.Count
open MS
private theorem retained {s z : Data} {n a d K e w b : ℕ} {k : ℕ → ℕ} {xs : List ℕ}
    (sep : Apart a xs.length d K)
    (safe : ∀ x ∈ xs, e+x < d ∨ d+K ≤ e+x)
    (base : Base n s) (regs : Regs s a d xs.length K e w b)
    (ids : At s a xs) (keys : Keys s e k xs) (keep : Stable s z 21) (fr : Frame s z d K) :
    Base n z ∧ Regs z a d xs.length K e w b ∧ At z a xs ∧ Keys z e k xs := by
  refine ⟨?_,?_,?_,?_⟩
  · exact ⟨(keep 0 (by decide)).trans base.1, (keep 1 (by decide)).trans base.2.1,
      (keep 9 (by decide)).trans base.2.2⟩
  · unfold Regs
    rw [keep 22 (by decide),keep 23 (by decide),keep 24 (by decide),
      keep 25 (by decide),keep 26 (by decide),keep 27 (by decide),keep 28 (by decide)]
    exact regs
  · intro i hi
    exact (fr _ (by unfold Apart at sep; omega)).trans (ids i hi)
  · exact fun x hx => (fr _ (safe x hx)).trans (keys x hx)

/-- One stable counting-sort pass. The first three stages write only to
    the directory, leaving all input IDs and key words available for scatter. -/
theorem digit_correct {scatter : Cmd} (h : ScatterSpec scatter) :
    DigitSpec (digitCmd scatter) := by
  intro n P X Y tape s a d K e w b k xs ha hd hb hp hw hw' ad ab db space base regs ids keys
  let f := digit k w K
  obtain ⟨total,perm,inj,locations⟩ := bins_spec xs f K (fun _ _ => Nat.mod_lt _ hp)
  have safe : ∀ x ∈ xs, e+x < d ∨ d+K ≤ e+x := fun x hx => (space x hx).2.2.1
  obtain ⟨i,ic,u,clear,us,uf,zero⟩ :=
    clear_correct P X Y tape s d K hd hp base regs.2.1 regs.2.2.2.1
  obtain ⟨ub,ur,ui,uk⟩ := retained ad safe base regs ids keys us uf
  obtain ⟨j,jc,v,count,vs,vf,counts⟩ :=
    count_correct P X Y (dropTape tape i) u a d K e w b k xs ha hd hp hw hw' ad
      (fun x hx => ⟨(space x hx).1,(space x hx).2.1,safe x hx⟩) ub ur ui uk zero
  obtain ⟨vb,vr,vi,vk⟩ := retained ad safe ub ur ui uk vs vf
  let tape' := dropTape (dropTape tape i) j
  obtain ⟨l,lc,r,prefixRun,rs,rf,ptrs⟩ :=
    prefix_correct P X Y tape' v d K b xs.length (hits xs f) hd hb hp vb
      vr.2.1 vr.2.2.2.1 vr.2.2.2.2.2.2 counts total
  obtain ⟨rb,rr,ri,rk⟩ := retained ad safe vb vr vi vk rs rf
  obtain ⟨m,mc,z,run,zs,zf,out⟩ :=
    h P X Y (dropTape tape' l) r a d K e w b k xs (bins xs f K) ha hd hb hp hw hw' ad ab db
      space rb rr ri rk ptrs perm.length_eq inj locations
  refine ⟨i+(j+(l+m)),by omega,z,.seq clear (.seq count (.seq prefixRun run)),?_,?_,out⟩
  · intro x hx
    rw [zs x hx,rs x hx,vs x hx,us x hx]
  · intro x hx hy
    rw [zf x hx hy,rf x hx,vf x hx,uf x hx]

theorem digit_pass_correct : DigitSpec (digitCmd scatterCmd) := digit_correct scatter_correct

end XYSort.RAM.Count
end

-- Solutions.RankInit
section
namespace XYSort.RAM.WT
open MS
theorem rankInit_correct {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (a m w t r h : ℕ)
    (hm : 0 < m) (fit : h+2*m+2^w < radix P n) (hb : Base n s)
    (hr : RankRegs s a m w t r h) :
    ∃ u ≤ 50*(m+1), ∃ z, Exec P X Y tape rankInit s u z ∧ Stable s z 32 ∧
      Frame s z h m ∧ Count.Regs z h (h+2*m) m (2^w) a 1 (h+m) ∧
      z.reg 29 = r ∧ z.reg 30 = t ∧ z.reg 31 = 1 ∧ Count.At z h (List.range m) := by
  have space : h+2*m < radix P n := lt_of_le_of_lt (Nat.le_add_right _ _) fit
  let R := fun (b : Data) => Count.Regs b h (h+2*m) m (2^w) a 1 (h+m) ∧
    b.reg 29 = r ∧ b.reg 30 = t ∧ b.reg 31 = 1
  have init : ∃ b, Exec P X Y tape (straight rankSetup) s 6 b ∧ Stable s b 32 ∧
      Frame s b h m ∧ R b ∧ b.reg 6 = 0 ∧ b.reg 7 = 0+m-1 ∧ b.reg 1 = 1 := by
    have sub : (m+radix P n-1) % radix P n = m-1 := by
      rw [show m+radix P n-1 = radix P n+(m-1) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]
    obtain ⟨h22,h24,h25,h26,h29,h30⟩ := hr
    refine ⟨_,straight_exec P X Y rankSetup tape s,?_,fun _ _ => rfl,?_⟩
    · intro j hj
      simp only [rankSetup,calculate,Prim.eval,Data.write,show j ≠ 6 by omega,
        show j ≠ 7 by omega,show j ≠ 28 by omega,show j ≠ 23 by omega,
        show j ≠ 27 by omega,show j ≠ 31 by omega,if_false]
    · simp (config := {decide := true}) only [R,Count.Regs,rankSetup,calculate,Prim.eval,
        Data.write,Op.eval,if_true,if_false,h22,h24,h25,h26,h29,h30,hb.2.1,
        Nat.mod_eq_of_lt (show 1 < radix P n by omega),
        Nat.mod_eq_of_lt (show h+m < radix P n by omega),
        Nat.mod_eq_of_lt (show h+m+m < radix P n by omega),
        Nat.zero_mod, Nat.zero_add,sub,and_self,true_and,and_true]
      omega
  obtain ⟨d,hd,sd,fd,rd,d6,d7,d1⟩ := init
  let I := fun (i : ℕ) (b : Data) => Stable s b 32 ∧ Frame s b h m ∧ R b ∧
    ∀ j < i, b.mem (h+j) = j
  have hI : I 0 d := ⟨sd,fd,rd,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  have step (i : ℕ) (hi : i < m) (b : Data) (v : ℕ → Fin (radix P n))
      (b6 : b.reg 6 = 0+i) (b7 : b.reg 7 = 0+m-1) (b1 : b.reg 1 = 1)
      (inv : I i b) :
      ∃ e, Exec P X Y v (straight rankFill) b 2 e ∧
        e.reg 6 = 0+i ∧ e.reg 7 = 0+m-1 ∧ e.reg 1 = 1 ∧
        I (i+1) (e.write (radix P n) 6 (0+i+1)) := by
    obtain ⟨sb,fb,rb,prev⟩ := inv
    have addr : h+i < radix P n := by omega
    refine ⟨_,straight_exec P X Y rankFill v b,b6,b7,b1,?_,?_,rb,?_⟩
    · intro j hj
      simp only [rankFill,calculate,Prim.eval,Data.write,Data.store,
        show j ≠ 6 by omega,show j ≠ 8 by omega,if_false,sb j hj]
    · intro j hj
      simp (config := {decide := true}) only [rankFill,calculate,Prim.eval,Data.write,
        Data.store,Op.eval,if_false,if_true,rb.1.1,b6,Nat.zero_add,Nat.mod_eq_of_lt addr,
        show j ≠ h+i by omega,fb j hj]
    · intro j hj
      simp (config := {decide := true}) only [rankFill,calculate,Prim.eval,Data.write,
        Data.store,Op.eval,if_false,if_true,rb.1.1,b6,Nat.zero_add,Nat.mod_eq_of_lt addr]
      by_cases he : j = i
      · subst j
        rw [if_pos rfl]
      · rw [if_neg (by omega),prev j (by omega)]
  obtain ⟨z,loop,_,_,_,sz,fz,⟨rz,z29,z30,z31⟩,ids⟩ :=
    exec_range P X Y (dropTape tape 6) d (straight rankFill) I 2
      (cur := 6) (last := 7) (one := 1) (base := 0) (m := m)
      (by decide) (by decide) (by omega) (by omega) d6 d7 d1 hI step
  refine ⟨6+((2+3)*m+2),by omega,z,.seq hd loop,sz,fz,rz,z29,z30,z31,?_⟩
  intro i hi
  rw [List.getElem_range]
  exact ids i (by simpa using hi)

end XYSort.RAM.WT
end

-- Solutions.SuffixMachine
section
namespace XYSort.RAM.WT
open Carry MS
private def RankState (s : Data) (a m w r h : ℕ) (x : ℕ → ℕ) (i : ℕ) (u : Data) :=
  Stable s u 32 ∧ Frame s u r (h+2*m+2^w-r) ∧ Ranks u r m w i x ∧
  u.reg 29 = r+i*m ∧ ∃ A B xs,
    ((A=h ∧ B=h+m) ∨ (A=h+m ∧ B=h)) ∧
    Count.Regs u A (h+2*m) m (2^w) (a+i*m) 1 B ∧
    Count.At u A xs ∧ xs.Perm (List.range m) ∧ Ordered w i x xs

variable {n a m w t r h i A B d K e j : ℕ} {s u v : Data} {x : ℕ → ℕ}
private theorem rank_base (base : Base n s) (keep : Stable s u j) : Base n u :=
  ⟨(keep 0 (by omega)).trans base.1,(keep 1 (by omega)).trans base.2.1,
    (keep 9 (by omega)).trans base.2.2⟩

private theorem keep_count (regs : Count.Regs s A d m K e 1 B) (keep : Stable s u 21) :
    Count.Regs u A d m K e 1 B := by
  unfold Count.Regs
  rw [keep 22 (by decide),keep 23 (by decide),keep 24 (by decide),
    keep 25 (by decide),keep 26 (by decide),keep 27 (by decide),keep 28 (by decide)]
  exact regs

private theorem rank_advance (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data)
    (ha : A < radix P n) (hb : B < radix P n)
    (he : e+m < radix P n) (hr : r+m < radix P n) (zero : s.reg 9 = 0)
    (regs : Count.Regs s A d m K e 1 B) (r29 : s.reg 29 = r) :
    ∃ z, Exec P X Y tape (straight rankAdvance) s 5 z ∧ z.mem = s.mem ∧
      Stable s z 29 ∧ Count.Regs z B d m K (e+m) 1 A ∧ z.reg 29 = r+m := by
  obtain ⟨ra,rd,rm,rK,re,rw',rb⟩ := regs
  refine ⟨_,straight_exec P X Y rankAdvance tape s,rfl,?_,?_⟩
  · intro j hj
    simp only [rankAdvance,calculate,Prim.eval,Data.write,show j ≠ 2 by omega,
      show j ≠ 22 by omega,show j ≠ 28 by omega,
      show j ≠ 26 by omega,show j ≠ 29 by omega,if_false]
  · simp (config := {decide := true}) only [Count.Regs,rankAdvance,calculate,Prim.eval,
      Op.eval,Data.write,if_true,if_false,ra,rd,rm,rK,re,rw',rb,r29,zero,add_zero,
      Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt he,
      Nat.mod_eq_of_lt hr,and_self]

private theorem rank_tick (st : RankState s a m w r h x i u) (R c : ℕ) :
    RankState s a m w r h x i (u.write R 31 c) := by
  obtain ⟨keep,fr,ranks,reg,A,B,xs,banks,regs,arr,perm,ord⟩ := st
  refine ⟨?_,fr,ranks,reg,A,B,xs,banks,regs,arr,perm,ord⟩
  intro j hj
  simp only [Data.write,show j ≠ 31 by omega,if_false,keep j hj]

private theorem rank_store {inverse : Cmd} (inv : InvSpec inverse) (P : Program)
    (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (u : Data) (xs : List ℕ)
    (hm : 0 < m) (room : r+i*m+m ≤ h) (fit : h+2*m+2^w < radix P n)
    (base : Base n s) (keep : Stable s u 32) (fr : Frame s u r (h+2*m+2^w-r))
    (prev : ∀ k < i, ∃ ys : List ℕ, ys.Perm (List.range m) ∧
      Ordered w k x ys ∧ Index u (r+k*m) ys)
    (r29 : u.reg 29 = r+i*m) (banks : (A=h ∧ B=h+m) ∨ (A=h+m ∧ B=h))
    (regs : Count.Regs u A (h+2*m) m (2^w) (a+i*m) 1 B) (arr : Count.At u A xs)
    (perm : xs.Perm (List.range m)) (ord : Ordered w i x xs) :
    ∃ c ≤ 30*m+10, ∃ z, Exec P X Y tape inverse u c z ∧ Stable u z 21 ∧
      RankState s a m w r h x i z := by
  have pos := Nat.two_pow_pos w
  obtain ⟨c,hc,z,run,zs,zf,idx⟩ := inv P X Y tape u A m (r+i*m) xs hm
    (by omega) (by omega) (by unfold Apart; omega) (rank_base base keep)
    ⟨regs.1,regs.2.2.1,r29⟩ arr perm
  refine ⟨c,hc,z,run,zs,?_,?_,?_,(zs 29 (by decide)).trans r29,A,B,xs,banks,
    keep_count regs zs,?_,perm,ord⟩
  · exact fun j hj => (zs j (by omega)).trans (keep j hj)
  · exact fun j hj => (zf j (by omega)).trans (fr j hj)
  · intro k hk
    by_cases he : k = i
    · subst k
      exact ⟨xs,perm,ord,idx⟩
    obtain ⟨ys,py,oy,iy⟩ := prev k (by omega)
    refine ⟨ys,py,oy,?_⟩
    intro j hj
    have bounded := List.mem_range.mp (py.mem_iff.mp (List.getElem_mem hj))
    have cap := Nat.mul_le_mul_right m (show k+1 ≤ i by omega)
    rw [Nat.succ_mul] at cap
    exact (zf _ (by omega)).trans (iy j hj)
  · exact fun j hj => (zf _ (by omega)).trans (arr j hj)

set_option maxHeartbeats 800000 in
private theorem rank_step {inverse : Cmd} (inv : InvSpec inverse) (P : Program)
    (X Y : Fin n → ℝ) (hm : 0 < m) (src : a+t*m ≤ r) (rows : r+(t+1)*m ≤ h)
    (fit : h+2*m+2^w < radix P n) (base : Base n s) (digits : Digits s a m w t x)
    (i : ℕ) (hi : i < t) (u : Data) (tape : ℕ → Fin (radix P n))
    (u31 : u.reg 31 = 1+i) (u30 : u.reg 30 = 1+t-1) (u1 : u.reg 1 = 1)
    (st : RankState s a m w r h x i u) :
    ∃ c z, Exec P X Y tape (rankBody inverse) u c z ∧ 0 ≤ c ∧ c ≤ 200*(m+2^w+1) ∧
      z.reg 31 = 1+i ∧ z.reg 30 = 1+t-1 ∧ z.reg 1 = 1 ∧
      RankState s a m w r h x (i+1) (z.write (radix P n) 31 (1+i+1)) := by
  obtain ⟨keep,fr,ranks,r29,A,B,xs,banks,regs,arr,perm,ord⟩ := st
  have pos := Nat.two_pow_pos w
  have cap := Nat.mul_le_mul_right m (show i+1 ≤ t from hi)
  rw [Nat.succ_mul] at cap rows
  have len := perm.length_eq.trans List.length_range
  have small (j : ℕ) (hj : j ∈ xs) : j < m := List.mem_range.mp (perm.mem_iff.mp hj)
  let k := fun j => block w i (x j)
  let f := Count.digit k 1 (2^w)
  let ys := Count.bins xs f (2^w)
  have keys : Count.Keys u (a+i*m) k xs := by
    intro j hj
    have sj := small j hj
    exact (fr _ (Or.inl (by omega))).trans (digits i hi j sj)
  obtain ⟨c,hc,v,pass,vs,vf,va⟩ := Count.digit_pass_correct P X Y tape u A
    (h+2*m) (2^w) (a+i*m) 1 B k xs
    (by omega) fit (by omega) pos (by decide) (by omega)
    (by unfold Apart; omega) (by unfold Apart; omega) (by unfold Apart; omega)
    (by
      intro j hj
      have sj := small j hj
      have bound : k j < 2^w := Nat.mod_lt _ pos
      exact ⟨by omega,by omega,Or.inl (by omega),Or.inl (by omega)⟩)
    (rank_base base keep) (by rw [len]; exact regs) arr keys
  obtain ⟨p,adv,pm,ps,pr,p29⟩ := rank_advance P X Y (dropTape tape c) v
    (by omega) (by omega) (by omega) (by omega)
    ((vs 9 (by decide)).trans (rank_base base keep).2.2) (keep_count regs vs)
    ((vs 29 (by decide)).trans r29)
  have kp : Stable s p 32 := fun j hj =>
    (ps j (by omega)).trans ((vs j (by omega)).trans (keep j hj))
  have fp : Frame s p r (h+2*m+2^w-r) := by
    intro j hj
    rw [pm,vf j (by omega) (by omega),fr j hj]
  have prev : ∀ k < i+1, ∃ zs : List ℕ, zs.Perm (List.range m) ∧
      Ordered w k x zs ∧ Index p (r+k*m) zs := by
    intro k hk
    obtain ⟨zs,pz,oz,iz⟩ := ranks k (by omega)
    refine ⟨zs,pz,oz,?_⟩
    intro j hj
    have bounded := List.mem_range.mp (pz.mem_iff.mp (List.getElem_mem hj))
    have lt := Nat.mul_le_mul_right m (show k ≤ i by omega)
    rw [pm,vf _ (by omega) (by omega)]
    exact iz j hj
  have py : ys.Perm (List.range m) :=
    (Count.bins_spec xs f (2^w) (fun _ _ => Nat.mod_lt _ pos)).2.1.trans perm
  have pa : Count.At p B ys := by
    intro j hj
    rw [pm]
    exact va j hj
  obtain ⟨l,hl,z,store,zs,out⟩ :=
    rank_store (A := B) (B := A) (a := a) (i := i+1) inv P X Y (dropTape (dropTape tape c) 5) p ys hm
      (by rw [Nat.succ_mul]; omega) fit base kp fp prev
      (by rw [Nat.succ_mul,← Nat.add_assoc]; exact p29)
      (by rcases banks with h|h; exact .inr h.symm; exact .inl h.symm)
      (by rw [Nat.succ_mul i,← Nat.add_assoc]; exact pr) pa py (ordered_next xs x w i ord)
  refine ⟨c+(5+l),z,.seq pass (.seq adv store),Nat.zero_le _,by omega,?_,?_,?_,rank_tick out _ _⟩
  · rw [zs 31 (by decide),ps 31 (by decide),vs 31 (by decide),u31]
  · rw [zs 30 (by decide),ps 30 (by decide),vs 30 (by decide),u30]
  · rw [zs 1 (by decide),ps 1 (by decide),vs 1 (by decide),u1]

/-- Store the inverse order for the empty suffix, then for each successively
longer suffix. No source word is touched by either sort or inversion. -/
theorem rank_correct {inverse : Cmd} (inv : InvSpec inverse) : RankSpec (rankCmd inverse) := by
  intro n P X Y tape s a m w t r h x hm _ht _hw src rows fit base regs digits
  have pos := Nat.two_pow_pos w
  have bound := Nat.le_mul_of_pos_right (t+1) hm
  obtain ⟨c,hc,u,init,us,uf,ur,u29,u30,u31,ua⟩ :=
    rankInit_correct P X Y tape s a m w t r h hm fit base regs
  have fr : Frame s u r (h+2*m+2^w-r) := fun j hj => uf j (by omega)
  obtain ⟨l,hl,v,store,vs,start⟩ :=
    rank_store (a := a) (i := 0) (A := h) (B := h+m) inv P X Y (dropTape tape c) u
      (List.range m) hm (by have := Nat.le_mul_of_pos_left m (show 0 < t+1 by omega); omega)
      fit base us fr (fun _ hk => (Nat.not_lt_zero _ hk).elim)
      (by simpa using u29) (.inl ⟨rfl,rfl⟩) (by simpa using ur) ua
      (.refl _) (ordered_zero m w x)
  have v31 : v.reg 31 = 1 := (vs 31 (by decide)).trans u31
  have v30 : v.reg 30 = 1+t-1 := by rw [vs 30 (by decide),u30]; omega
  have v1 : v.reg 1 = 1 := (rank_base base start.1).2.1
  obtain ⟨d,z,run,_,hd,_,_,_,zs,zf,zr,_⟩ :=
    exec_range_bounds P X Y (dropTape (dropTape tape c) l) v (rankBody inverse)
      (RankState s a m w r h x) (fun _ => 0) (fun _ => 200*(m+2^w+1))
      (cur := 31) (last := 30) (one := 1) (base := 1) (m := t)
      (by decide) (by decide) (by omega) (by omega) v31 v30 v1 start
      (rank_step inv P X Y hm src rows fit base digits)
  refine ⟨c+(l+d),?_,z,.seq init (.seq store run),zs,zf,zr⟩
  rw [rangeCost_const] at hd
  have cap := Nat.mul_le_mul_right t (show 200*(m+2^w+1)+3 ≤ 400*(m+2^w+1) by omega)
  rw [Nat.mul_comm 400 (t+1),Nat.mul_assoc,Nat.add_mul t 1,Nat.one_mul,
    Nat.mul_comm t]
  omega

end XYSort.RAM.WT
end

-- Solutions.BuildTables
section
namespace XYSort.RAM.WT
open MS
def TableRegs (s : Data) (a m w t q b r h : ℕ) :=
  ResRegs s a m w t q b ∧ s.reg 33 = h ∧ s.reg 34 = r ∧ s.reg 35 = a ∧
    s.reg 36 = t ∧ s.reg 37 = m

def TableSpec (cmd : Cmd) : Prop :=
  ∀ {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (a m w t q b r h : ℕ) (x : ℕ → ℕ),
    0 < m → 0 < t → 0 < w → 0 < q → q*2^w < radix P n →
    a+t*m ≤ b → b+(t+1)*m ≤ r → r+(t+1)*m ≤ h → h+2*m+2^w < radix P n →
    Base n s → TableRegs s a m w t q b r h → Digits s a m w t x →
    (∀ j < m, x j < 2^(t*w)) →
    ∃ u ≤ 600*(t+1)*(m+2^w+1), ∃ z, Exec P X Y tape cmd s u z ∧ Stable s z 37 ∧
      Frame s z b (h+2*m+2^w-b) ∧ Digits z a m w t x ∧
      Residues z b m w t q x ∧ Ranks z r m w t x

/-- A register is preserved if no instruction has it as its destination. -/
def avoidsReg (j : ℕ) : Cmd → Bool
  | .skip => true
  | .prim p =>
    match p with
    | .store _ _ => true
    | .const d _ | .bin d _ _ _ | .load d _ | .query d _ _ | .random d => j != d
  | .seq c d | .ifLE _ _ c d => avoidsReg j c && avoidsReg j d
  | .whileLE _ _ c => avoidsReg j c

theorem reg_unchanged {n u j : ℕ} {P : Program} {X Y : Fin n → ℝ}
    {tape : ℕ → Fin (radix P n)} {s z : Data} {cmd : Cmd}
    (e : Exec P X Y tape cmd s u z) (h : avoidsReg j cmd = true) :
    z.reg j = s.reg j := by
  induction e with
  | skip | whileFalse => rfl
  | prim p =>
    cases p <;> simp [avoidsReg] at h <;> simp [Prim.eval,Data.store,Data.write,h]
  | seq _ _ ia ib =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true _ _ |>.mp h
    exact (ib hb).trans (ia ha)
  | ifTrue _ _ ih => exact ih ((Bool.and_eq_true _ _).mp h).1
  | ifFalse _ _ ih => exact ih ((Bool.and_eq_true _ _).mp h).2
  | whileTrue _ _ _ ia ib => exact (ib h).trans (ia h)

private theorem table_setup {n a m w t q b r h : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s v : Data) (hm : 0 < m)
    (src : a+t*m ≤ r) (rows : r+(t+1)*m ≤ h) (fit : h+2*m+2^w < radix P n)
    (base : Base n s) (regs : TableRegs s a m w t q b r h)
    (keep : Stable s v 32) (rad : v.reg 25 = s.reg 25) :
    ∃ d, Exec P X Y tape (straight tableSetup) v 5 d ∧ Stable s d 32 ∧
      d.mem = v.mem ∧ Base n d ∧ RankRegs d a m w t r h := by
  obtain ⟨res,r33,r34,r35,r36,r37⟩ := regs
  have r25 := res.2.2.2.1
  have mt := Nat.le_mul_of_pos_right (t+1) hm
  have fa : a < radix P n := by omega
  have fr : r < radix P n := by omega
  have fh : h < radix P n := by omega
  have fm : m < radix P n := by omega
  have ft : t < radix P n := by omega
  refine ⟨_,straight_exec P X Y tableSetup tape v,?_,rfl,?_,?_⟩
  · intro i hi
    simp only [tableSetup,calculate,Prim.eval,Data.write,show i ≠ 22 by omega,
      show i ≠ 24 by omega, show i ≠ 26 by omega, show i ≠ 29 by omega,
      show i ≠ 30 by omega,if_false,keep i hi]
  · exact ⟨(keep 0 (by decide)).trans base.1,(keep 1 (by decide)).trans base.2.1,
      (keep 9 (by decide)).trans base.2.2⟩
  · simp (config := {decide := true}) only [RankRegs,tableSetup,calculate,Prim.eval,
      Data.write,Op.eval,if_false,if_true,keep 9 (by decide),keep 33 (by decide),
      keep 34 (by decide),keep 35 (by decide),keep 36 (by decide),keep 37 (by decide),
      base.2.2,rad,r25,r33,r34,r35,r36,r37,Nat.add_zero,Nat.mod_eq_of_lt fa,
      Nat.mod_eq_of_lt fr,Nat.mod_eq_of_lt fh,Nat.mod_eq_of_lt fm,Nat.mod_eq_of_lt ft,and_self]

theorem table_correct : TableSpec tableCmd := by
  intro n P X Y tape s a m w t q b r h x hm ht hw hq prod src rows scratch fit
    base regs digits hx
  have pow := Nat.two_pow_pos w
  obtain ⟨c,hc,v,res,vs,vf,vr⟩ :=
    res_correct P X Y tape s a m w t q b x hm ht hw hq prod src (by omega)
      base regs.1 digits hx
  have rad : v.reg 25 = s.reg 25 := reg_unchanged res (by decide +kernel)
  obtain ⟨d,setup,ds,dm,db,dr⟩ :=
    table_setup P X Y (dropTape tape c) s v hm (by omega) scratch fit base regs vs rad
  have dd : Digits d a m w t x := by
    intro k hk j hj
    have cap := Nat.mul_le_mul_right m (show k+1 ≤ t from hk)
    rw [Nat.succ_mul] at cap
    rw [dm,vf _ (Or.inl (by omega)),digits k hk j hj]
  obtain ⟨p,hp,z,run,zs,zf,zr⟩ :=
    rank_correct inv_correct P X Y (dropTape (dropTape tape c) 5) d a m w t r h x
      hm ht hw (by omega) scratch fit db dr dd
  refine ⟨c+(5+p),?_,z,.seq res (.seq setup run),?_,?_,?_,?_,zr⟩
  · have le := Nat.mul_le_mul_left (t+1) (show m+1 ≤ m+2^w+1 by omega)
    have pos : 0 < (t+1)*(m+2^w+1) := Nat.mul_pos (Nat.succ_pos t) (Nat.succ_pos (m+2^w))
    rw [Nat.mul_assoc 100] at hc
    rw [Nat.mul_assoc 400] at hp
    rw [Nat.mul_assoc 600]
    omega
  · intro i hi
    exact (zs i (by omega)).trans (ds i (by omega))
  · intro i hi
    rw [zf _ (by omega),dm,vf _ (by omega)]
  · intro k hk j hj
    have cap := Nat.mul_le_mul_right m (show k+1 ≤ t from hk)
    rw [Nat.succ_mul] at cap
    rw [zf _ (Or.inl (by omega)),dd k hk j hj]
  · intro k hk j hj
    have cap := Nat.mul_le_mul_right m hk
    rw [Nat.succ_mul] at rows
    rw [zf _ (Or.inl (by omega)),dm,vr k hk j hj]

end XYSort.RAM.WT
end

-- Solutions.ComplementTable
section
namespace XYSort.RAM.WT
open Carry MS
theorem block_complement {w t k b : ℕ} (hk : k < t) (hb : b < 2^(t*w)) :
    block w k (Carry.complement (t*w) b) = 2^w - 1 - block w k b := by
  let c := Carry.complement (t*w) b
  have hs (d : ℕ) (hd : d ≤ t*w) : suffix d c + suffix d b + 1 = 2^d := by
    unfold c
    rw [complementary hd hb]
    have hv := suffix_lt d b
    omega
  have hh : k*w+w ≤ t*w := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hk
  have h0 := hs (k*w) (by omega)
  have h1 := hs (k*w+w) hh
  rw [suffix_extend,suffix_extend,Nat.pow_add] at h1
  have eq : block w k c + block w k b + 1 = 2^w := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (k*w))
    unfold block
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_add]
    omega
  change block w k c = _
  omega

private theorem offset_inj {k k' n j j' : ℕ} (h : j < n) (h' : j' < n)
    (eq : k*n+j = k'*n+j') : k = k' ∧ j = j' := by
  rcases lt_trichotomy k k' with hl | he | hg
  · have ht := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hl)
    rw [Nat.succ_mul] at ht
    omega
  · subst k'
    exact ⟨rfl, Nat.add_left_cancel eq⟩
  · have ht := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hg)
    rw [Nat.succ_mul] at ht
    omega

private theorem sub_mod {a b B : ℕ} (h : b ≤ a) (lt : a < B) :
    (a + B - b) % B = a - b := by
  rw [show a+B-b = B+(a-b) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

set_option maxHeartbeats 800000 in
private theorem augment_step {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (a w t i y : ℕ)
    (hn : 0 < n) (hi : i < t*n)
    (fit : a+t*(3*n) < radix P n) (ww : 2^w < radix P n)
    (r0 : s.reg 0 = n) (r2 : s.reg 2 = 0+i) (r4 : s.reg 4 = 2^w-1)
    (ra : s.reg 22 = a) (rm : s.reg 24 = 3*n)
    (hd : s.mem (a+i/n*(3*n)+(n+i%n)) = block w (i/n) y)
    (hy : y < 2^(t*w)) :
    ∃ z, Exec P X Y tape (straight augmentStep) s 10 z ∧
      (∀ j, j < 5 ∨ j = 9 ∨ 14 < j → z.reg j = s.reg j) ∧
      ∀ p, z.mem p = if p = a+i/n*(3*n)+(2*n+i%n)
        then block w (i/n) (Carry.complement (t*w) y) else s.mem p := by
  refine ⟨_,straight_exec P X Y augmentStep tape s,?_,?_⟩
  · intro j hj
    simp only [augmentStep,calculate,Prim.eval,Data.write,Data.store,
      show j ≠ 5 by omega, show j ≠ 6 by omega, show j ≠ 7 by omega,
      show j ≠ 8 by omega, show j ≠ 10 by omega, show j ≠ 11 by omega,
      show j ≠ 12 by omega, show j ≠ 13 by omega, show j ≠ 14 by omega, if_false]
  intro p
  have hk := (Nat.div_lt_iff_lt_mul hn).mpr hi
  have hj := Nat.mod_lt i hn
  have endrow := Nat.mul_le_mul_right (3*n) (Nat.succ_le_of_lt hk)
  rw [Nat.succ_mul] at endrow
  have hh := Nat.le_mul_of_pos_right (i/n) (show 0 < 3*n by omega)
  have c5 : i/n < radix P n := by omega
  have c6 : i%n < radix P n := by omega
  have c7 : i/n*(3*n) < radix P n := by omega
  have c8 : a+i/n*(3*n) < radix P n := by omega
  have c10 : a+i/n*(3*n)+n < radix P n := by omega
  have c11 : a+i/n*(3*n)+n+i%n < radix P n := by omega
  have c14 : a+i/n*(3*n)+n+i%n+n < radix P n := by omega
  have bd : block w (i/n) y < 2^w := Nat.mod_lt _ (Nat.two_pow_pos _)
  have c12 := bd.trans ww
  have c13 := sub_mod (show block w (i/n) y ≤ 2^w-1 by omega)
    (show 2^w-1 < radix P n by omega)
  have read : s.mem (a+i/n*(3*n)+n+i%n) = block w (i/n) y := by
    rw [Nat.add_assoc _ n,hd]
  have dest : a+i/n*(3*n)+n+i%n+n = a+i/n*(3*n)+(2*n+i%n) := by omega
  rw [block_complement hk hy]
  simp (config := {decide := true}) only [augmentStep,calculate,Prim.eval,Data.write,
    Data.store,Op.eval,if_true,if_false,r0,r2,r4,ra,rm,Nat.zero_add,Nat.mod_eq_of_lt c5,
    Nat.mod_eq_of_lt c6,Nat.mod_eq_of_lt c7,Nat.mod_eq_of_lt c8,Nat.mod_eq_of_lt c10,
    Nat.mod_eq_of_lt c11,Nat.mod_eq_of_lt c12,Nat.mod_eq_of_lt c14,read,c13]
  rw [dest]

set_option maxHeartbeats 800000 in
/-- One iteration per block of each B key. Each reads B and writes its complement
to the spare third of the same block row, preserving the first two thirds. -/
theorem augment_correct {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (a w t : ℕ) (x : ℕ → ℕ)
    (hn : 0 < n) (ht : 0 < t) (fit : a+t*(3*n) < radix P n) (ww : 2^w < radix P n)
    (base : Base n s) (ra : s.reg 22 = a) (rm : s.reg 24 = 3*n)
    (rw' : s.reg 25 = 2^w) (rt : s.reg 27 = t)
    (hd : ∀ k < t, ∀ j < 2*n, s.mem (a+k*(3*n)+j) = block w k (x j))
    (hx : ∀ j < 2*n, x j < 2^(t*w)) :
    ∃ u ≤ 100*(t+1)*(3*n+1), ∃ z, Exec P X Y tape augmentCmd s u z ∧
      Stable s z 21 ∧ Frame s z a (t*(3*n)) ∧ Digits z a (3*n) w t (augment n w t x) := by
  let I := fun (i : ℕ) (b : Data) =>
    Stable s b 21 ∧ Frame s b a (t*(3*n)) ∧ b.reg 4 = 2^w-1 ∧
    ∀ k < t, ∀ j < 3*n, j < 2*n ∨ k*n + (j-2*n) < i →
      b.mem (a+k*(3*n)+j) = block w k (augment n w t x j)
  have pos := Nat.mul_pos ht hn
  have small : t*n < radix P n :=
    (Nat.mul_le_mul_left t (show n ≤ 3*n by omega)).trans_lt
      ((Nat.le_add_left _ _).trans_lt fit)
  have init : ∃ b, Exec P X Y tape (straight augmentSetup) s 4 b ∧ I 0 b ∧
      b.reg 2 = 0 ∧ b.reg 3 = 0+t*n-1 ∧ b.reg 1 = 1 := by
    have s3 := sub_mod pos small
    have s4 := sub_mod (Nat.two_pow_pos w) ww
    refine ⟨_,straight_exec P X Y augmentSetup tape s,
      ⟨?_,fun _ _ => rfl,?_,?_⟩,?_⟩
    · intro j hj
      simp only [augmentSetup,calculate,Prim.eval,Data.write,show j ≠ 2 by omega,
        show j ≠ 3 by omega,show j ≠ 4 by omega,if_false]
    · simp (config := {decide := true}) only [augmentSetup,calculate,Prim.eval,Data.write,
        Op.eval,if_true,if_false,rw',base.2.1,s4]
    · intro k hk j _ hj
      have hj' : j < 2*n := by omega
      rw [augment,if_pos hj']
      exact hd k hk j hj'
    · simp (config := {decide := true}) only [augmentSetup,calculate,Prim.eval,Data.write,
        Op.eval,if_true,if_false,rt,base.1,base.2.1,Nat.zero_add,Nat.zero_mod,
        Nat.mod_eq_of_lt small,s3,and_self]
  obtain ⟨d,hd0,hI,d2,d3,d1⟩ := init
  have step (i : ℕ) (hi : i < t*n) (b : Data) (v : ℕ → Fin (radix P n))
      (b2 : b.reg 2 = 0+i) (b3 : b.reg 3 = 0+t*n-1) (b1 : b.reg 1 = 1)
      (inv : I i b) :
      ∃ e, Exec P X Y v (straight augmentStep) b 10 e ∧
        e.reg 2 = 0+i ∧ e.reg 3 = 0+t*n-1 ∧ e.reg 1 = 1 ∧
        I (i+1) (e.write (radix P n) 2 (0+i+1)) := by
    obtain ⟨sb,fb,b4,prev⟩ := inv
    have hk := (Nat.div_lt_iff_lt_mul hn).mpr hi
    have hj := Nat.mod_lt i hn
    have key : n+i%n < 2*n := by omega
    have src := prev (i/n) hk (n+i%n) (by omega) (.inl key)
    rw [augment,if_pos key] at src
    obtain ⟨e,run,keep,mem⟩ := augment_step P X Y v b a w t i _ hn hi fit ww
      ((sb 0 (by decide)).trans base.1) b2 b4 ((sb 22 (by decide)).trans ra)
      ((sb 24 (by decide)).trans rm) src (hx _ key)
    refine ⟨e,run,(keep 2 (by decide)).trans b2,(keep 3 (by decide)).trans b3,
      (keep 1 (by decide)).trans b1,?_,?_,?_,?_⟩
    · intro j hj'
      simp only [Data.write,show j ≠ 2 by omega,if_false,keep j (by omega),sb j hj']
    · intro p hp
      have endrow := Nat.mul_le_mul_right (3*n) (Nat.succ_le_of_lt hk)
      rw [Nat.succ_mul] at endrow
      change e.mem p = _
      rw [mem,if_neg (by omega),fb p hp]
    · exact (keep 4 (by decide)).trans b4
    · intro k hk' j hj' old
      change e.mem _ = _
      rw [mem]
      split
      next addr =>
        rw [Nat.add_assoc,Nat.add_assoc] at addr
        obtain ⟨rfl,rfl⟩ := offset_inj hj' (show 2*n+i%n < 3*n by omega)
          (Nat.add_left_cancel addr)
        rw [augment,if_neg (by omega),show 2*n+i%n-n = n+i%n by omega]
      next missed =>
        apply prev k hk' j hj'
        by_cases h : j < 2*n
        · exact .inl h
        right
        have val : i/n*n+i%n = i := by rw [Nat.mul_comm,Nat.div_add_mod]
        have diff : k*n+(j-2*n) ≠ i := by
          intro eq
          obtain ⟨e1,e2⟩ := offset_inj (show j-2*n < n by omega) hj (eq.trans val.symm)
          apply missed
          rw [e1,show j = 2*n+i%n by omega]
        omega
  obtain ⟨z,loop,_,_,_,sz,fz,_,ids⟩ :=
    exec_range P X Y (dropTape tape 4) d (straight augmentStep) I 10
      (cur := 2) (last := 3) (one := 1) (base := 0) (m := t*n)
      (by decide) (by decide) (by omega) (by omega) d2 d3 d1 hI step
  refine ⟨4+((10+3)*(t*n)+2),?_,z,.seq hd0 loop,sz,fz,?_⟩
  · rw [show 100*(t+1)*(3*n+1) = 300*(t*n)+100*t+300*n+100 by ring]
    omega
  · intro k hk j hj
    have endrow := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hk)
    rw [Nat.succ_mul] at endrow
    exact ids k hk j hj (.inr (by omega))

end XYSort.RAM.WT
end

-- Solutions.IndexBuild
section
namespace XYSort.RAM.WT
open Carry MS
theorem Base.stays {n k : ℕ} {s z : Data} (b : MS.Base n s) (u : Stable s z k) : MS.Base n z :=
  ⟨(u 0 (by omega)).trans b.1,(u 1 (by omega)).trans b.2.1,(u 9 (by omega)).trans b.2.2⟩

theorem augment_head {n w t j : ℕ} {x : ℕ → ℕ} (h : j < 2*n) :
    augment n w t x j = x j := if_pos h

theorem Built.source {s : Data} {n a w t q : ℕ} {x : ℕ → ℕ} (h : Built s n a w t q x) :
    Source s n a w t x := by
  intro k hk j hj
  rw [h.1 k hk j (by omega),augment_head hj]

theorem Built.frame {s z : Data} {n a w t q : ℕ} {x : ℕ → ℕ} (h : Built s n a w t q x)
    (hf : ∀ i < after n a w t, z.mem i = s.mem i) : Built z n a w t q x := by
  have pow := Nat.two_pow_pos w
  have r := h.2.2.1
  refine ⟨?_,?_,?_,h.2.2.2⟩
  · intro k hk j hj
    have le := Nat.mul_le_mul_right (3*n) (show k+1 ≤ t from hk)
    rw [Nat.succ_mul] at le
    rw [hf _ (by unfold after workAddr rankAddr resAddr; omega),h.1 _ hk _ hj]
  · intro k hk j hj
    have le := Nat.mul_le_mul_right (3*n) hk
    rw [hf _ (by unfold after workAddr rankAddr; rw [Nat.succ_mul t]; omega),h.2.1 _ hk _ hj]
  · intro k hk
    obtain ⟨xs,perm,ord,ind⟩ := r k hk
    refine ⟨xs,perm,ord,?_⟩
    intro j hj
    have lim : xs[j] < 3*n := List.mem_range.mp (perm.mem_iff.mp (List.getElem_mem hj))
    have le := Nat.mul_le_mul_right (3*n) hk
    rw [hf _ (by unfold after workAddr; rw [Nat.succ_mul t]; omega),ind j hj]

set_option maxHeartbeats 1200000 in
theorem index_setup {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (src a w t q : ℕ) (hn : 0<n) (_hs : 42 < src)
    (fit : after n a w t < radix P n) (small : q < radix P n)
    (base : MS.Base n s) (ra : s.reg src=a) (rt : s.reg 44=t) (rw' : s.reg 45=w)
    (rq : s.reg 46=q) :
    ∃ z, Exec P X Y tape (straight (indexSetup src)) s 15 z ∧ z.mem = s.mem ∧
      Stable s z 37 ∧ TableRegs z a (3*n) w t q (resAddr n a t) (rankAddr n a t) (workAddr n a t) := by
  refine ⟨_,straight_exec P X Y (indexSetup src) tape s,rfl,?_,?_⟩
  · intro j hj
    simp only [indexSetup,calculate,Prim.eval,Data.write,show j ≠ 22 by omega,show j ≠ 23 by omega,
      show j ≠ 24 by omega,show j ≠ 25 by omega,show j ≠ 26 by omega,show j ≠ 27 by omega,
      show j ≠ 33 by omega,show j ≠ 34 by omega,show j ≠ 35 by omega,show j ≠ 36 by omega,
      show j ≠ 37 by omega,show j ≠ 2 by omega,if_false]
  have pow := Nat.two_pow_pos w
  have lt := Nat.le_mul_of_pos_right (t+1) (show 0<3*n by omega)
  unfold after workAddr rankAddr resAddr at fit
  have z3 : 3 < radix P n := by omega
  have za : a < radix P n := by omega
  have zm : 3*n < radix P n := by omega
  have zt : t < radix P n := by omega
  have zw : 2^w < radix P n := by omega
  have zt1 : t+1 < radix P n := by omega
  have zl : t*(3*n) < radix P n := by omega
  have zb : a+t*(3*n) < radix P n := by omega
  have zk : (t+1)*(3*n) < radix P n := by omega
  have zr : a+t*(3*n)+(t+1)*(3*n) < radix P n := by omega
  have zh : a+t*(3*n)+(t+1)*(3*n)+(t+1)*(3*n) < radix P n := by omega
  simp (config := {decide := true}) only [TableRegs,ResRegs,indexSetup,calculate,Prim.eval,Op.eval,
    Data.write,if_true,if_false,base.1,base.2.1,base.2.2,ra,rt,rw',rq,Nat.shiftLeft_eq,one_mul,
    Nat.add_zero,Nat.mod_eq_of_lt z3,Nat.mod_eq_of_lt za,Nat.mod_eq_of_lt zm,Nat.mod_eq_of_lt zt,
    Nat.mod_eq_of_lt zw,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt zt1,Nat.mod_eq_of_lt zl,
    Nat.mod_eq_of_lt zb,Nat.mod_eq_of_lt zk,Nat.mod_eq_of_lt zr,Nat.mod_eq_of_lt zh,
    workAddr,rankAddr,resAddr,and_self]

theorem index_correct {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (src a w t q : ℕ) (x : ℕ → ℕ) (hn : 0<n) (hs : 42 < src)
    (ht : 0<t) (hw : 0<w) (hq : 0<q) (fit : after n a w t < radix P n)
    (prod : q*2^w < radix P n) (base : MS.Base n s) (ra : s.reg src=a)
    (rt : s.reg 44=t) (rw' : s.reg 45=w) (rq : s.reg 46=q)
    (hd : Source s n a w t x) (hx : ∀ j<2*n, x j < 2^(t*w)) :
    ∃ u ≤ 720*(t+1)*(3*n+2^w+1), ∃ z, Exec P X Y tape (indexCmd src) s u z ∧
      Stable s z 37 ∧ Frame s z a (after n a w t - a) ∧ Built z n a w t q x := by
  have pow := Nat.two_pow_pos w
  have small := (Nat.le_mul_of_pos_right q (Nat.two_pow_pos w)).trans_lt prod
  obtain ⟨v,ev,mv,sv,regs⟩ := index_setup P X Y tape s src a w t q hn hs fit small base ra rt rw' rq
  have space := fit
  unfold after workAddr rankAddr resAddr at space
  have hd' : Source v n a w t x := by unfold Source at *; rw [mv]; exact hd
  obtain ⟨u,hu,d,ed,sd,fd,dg⟩ := augment_correct P X Y (dropTape tape 15) v a w t x hn ht
    (by omega) (by omega) (Base.stays base sv) regs.1.1 regs.1.2.2.1 regs.1.2.2.2.1
    regs.1.2.2.2.2.2 hd' hx
  have rd : TableRegs d a (3*n) w t q (resAddr n a t) (rankAddr n a t) (workAddr n a t) := by
    unfold TableRegs ResRegs
    rw [sd 22 (by decide),sd 23 (by decide),sd 24 (by decide),sd 25 (by decide),
      sd 26 (by decide),sd 27 (by decide),sd 33 (by decide),sd 34 (by decide),
      sd 35 (by decide),sd 36 (by decide),sd 37 (by decide)]
    exact regs
  have lim (j : ℕ) (hj : j < 3*n) : augment n w t x j < 2^(t*w) := by
    unfold augment Carry.complement
    split
    · exact hx _ (by omega)
    · have := Nat.two_pow_pos (t*w)
      omega
  obtain ⟨l,hl,z,ez,sz,fz,all⟩ := table_correct P X Y (dropTape (dropTape tape 15) u)
    d a (3*n) w t q (resAddr n a t) (rankAddr n a t) (workAddr n a t)
    (augment n w t x) (by omega) ht hw hq prod le_rfl le_rfl le_rfl fit
    (Base.stays (Base.stays base sv) sd) rd dg lim
  refine ⟨15+(u+l),?_,z,.seq ev (.seq ed ez),?_,?_,all.1,all.2.1,all.2.2,?_,?_⟩
  · have le := Nat.mul_le_mul_left (t+1) (show 3*n+1 ≤ 3*n+2^w+1 by omega)
    have pos : 0 < (t+1)*(3*n+2^w+1) := Nat.mul_pos (Nat.succ_pos t) (Nat.succ_pos (3*n+2^w))
    rw [Nat.mul_assoc 100] at hu
    rw [Nat.mul_assoc 600] at hl
    rw [Nat.mul_assoc 720]
    omega
  · intro i hi
    exact (sz i hi).trans ((sd i (by omega)).trans (sv i hi))
  · intro i hi
    unfold after workAddr rankAddr resAddr at hi
    unfold workAddr rankAddr resAddr at fz
    rw [fz _ (by omega), fd _ (by omega),mv]
  · intro j hj
    rw [augment_head (j := n+j) (by omega),augment,if_neg (by omega),show 2*n+j-n=n+j by omega]
  · intro j hj
    rw [augment_head (by omega)]
    exact hx _ (by omega)

end XYSort.RAM.WT
end

-- Solutions.SmallLists
section
namespace XYSort
open Finset Filter
namespace Small
variable {n : ℕ}
end Small
theorem modelBits_eventually :
    ∀ᶠ n : ℕ in atTop, modelBits n ≤ n^2 ∧ modelBits n + 3 ≤ 120000002*n*ell n := by
  filter_upwards [eventually_polylog 120000002 1 (by decide),
    eventually_ge_atTop 120000000] with n h hn
  rw [pow_one] at h
  have he := (parameter_bounds (show 2 ≤ n by omega)).1
  have h₁ : 120000002*n*ell n ≤ n^2 := by
    rw [mul_right_comm,pow_two]
    exact Nat.mul_le_mul_right _ h
  have h₂ := Nat.mul_le_mul hn he
  have h₃ : modelBits n + 3 ≤ 120000002*n*ell n := by
    rw [modelBits,if_pos hn,mul_assoc,mul_assoc]
    omega
  exact ⟨(Nat.le_add_right _ 3).trans (h₃.trans h₁),h₃⟩

end XYSort
end

-- Solutions.ScaleSetup
section
namespace XYSort.RAM
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
private theorem exec_logStep (tape : ℕ → Fin (radix P n)) (s : Data)
    {i : ℕ} (h3 : s.reg 3 = 1) (h5 : s.reg 5 = i)
    (space : 2^(i+1)+1 < radix P n) :
    ∃ z, Exec P X Y tape (straight logStep) s 3 z ∧
      z.reg 2 = 2^(i+1)+1 ∧ z.reg 5 = i+1 ∧
      (∀ j, j ≠ 2 → j ≠ 5 → z.reg j = s.reg j) ∧ z.mem = s.mem := by
  have h : i+1 < 2^(i+1) := Nat.lt_two_pow_self
  have a : i+1 < radix P n := by omega
  have b : 2^(i+1) < radix P n := by omega
  refine ⟨_,straight_exec P X Y logStep tape s,?_,?_,?_,rfl⟩
  · simp (config := {decide := true}) only [logStep,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,h3,h5,Nat.shiftLeft_eq,one_mul,Nat.mod_eq_of_lt a,
      Nat.mod_eq_of_lt b,Nat.mod_eq_of_lt space]
  · simp [logStep,calculate,Prim.eval,Data.write,Op.eval,h3,h5,Nat.mod_eq_of_lt a]
  · intro j h2 h5'
    simp [logStep,calculate,Prim.eval,Data.write,h2,h5']

private theorem exec_logLoop (tape : ℕ → Fin (radix P n)) (s : Data)
    {x i m : ℕ} (len : i+m = Nat.clog 2 x)
    (h1 : s.reg 1 = x) (h2 : s.reg 2 = 2^i+1) (h3 : s.reg 3 = 1) (h5 : s.reg 5 = i)
    (space : 2^(Nat.clog 2 x)+1 < radix P n) :
    ∃ z, Exec P X Y tape logLoop s (5*m+2) z ∧ z.reg 5 = Nat.clog 2 x ∧
      (∀ j, j ≠ 2 → j ≠ 5 → z.reg j = s.reg j) ∧ z.mem = s.mem := by
  induction m generalizing i s tape with
  | zero =>
    have hx := Nat.le_pow_clog (show 1 < 2 by decide) x
    rw [← len,Nat.add_zero] at hx
    exact ⟨s,.whileFalse (by omega),by omega,fun _ _ _ => rfl,rfl⟩
  | succ m ih =>
    have lt : i < Nat.clog 2 x := by omega
    have test : 2^i < x := (Nat.lt_clog_iff_pow_lt (by decide)).mp lt
    have pw := Nat.pow_le_pow_right (by decide : 0 < 2) (show i+1 ≤ Nat.clog 2 x from lt)
    obtain ⟨r,step,r2,r5,regs,mem⟩ := exec_logStep P X Y (dropTape tape 1) s h3 h5 (by omega)
    obtain ⟨z,loop,z5,rest,mem'⟩ := ih (dropTape tape 5) r (i := i+1) (by omega)
      ((regs _ (by decide) (by decide)).trans h1) r2
      ((regs _ (by decide) (by decide)).trans h3) r5
    refine ⟨z,?_,z5,fun j a b => (rest j a b).trans (regs j a b),mem'.trans mem⟩
    rw [show 5*(m+1)+2 = 1+3+1+(5*m+2) by omega]
    exact .whileTrue (by omega) step loop

theorem exec_logSetup (tape : ℕ → Fin (radix P n)) (s : Data) {x : ℕ}
    (h1 : s.reg 1 = x) (h3 : s.reg 3 = 1)
    (space : 2^(Nat.clog 2 x)+1 < radix P n) :
    ∃ z, Exec P X Y tape logSetup s (logTime x) z ∧ z.reg 5 = Nat.clog 2 x ∧
      (∀ j, j ≠ 2 → j ≠ 5 → z.reg j = s.reg j) ∧ z.mem = s.mem := by
  let code : List Prim := [.const 2 2,.const 5 0]
  let r := calculate P X Y tape s code
  have two : 2 < radix P n := by have := Nat.two_pow_pos (Nat.clog 2 x); omega
  have r2 : r.reg 2 = 2^0+1 := by simp [r,code,calculate,Prim.eval,Data.write,Nat.mod_eq_of_lt two]
  have r5 : r.reg 5 = 0 := by simp [r,code,calculate,Prim.eval,Data.write]
  have regs (j : ℕ) (a : j ≠ 2) (b : j ≠ 5) : r.reg j = s.reg j := by
    simp [r,code,calculate,Prim.eval,Data.write,a,b]
  obtain ⟨z,loop,z5,rest,mem⟩ := exec_logLoop P X Y (dropTape tape 2) r
    (zero_add (Nat.clog 2 x)) ((regs _ (by decide) (by decide)).trans h1) r2
    ((regs _ (by decide) (by decide)).trans h3) r5 space
  refine ⟨z,?_,z5,fun j a b => (rest j a b).trans (regs j a b),mem⟩
  rw [show logTime x = 2+(5*Nat.clog 2 x+2) by unfold logTime; omega]
  exact .seq (straight_exec P X Y code tape s) loop

end XYSort.RAM
end

-- Solutions.IndexLayout
section
namespace XYSort.RAM.WT
open MS
theorem layout_safe : ClockSafe layoutCmd := by unfold ClockSafe; decide +kernel

theorem layout_det : ClockDeterministic layoutCmd := by unfold ClockDeterministic; decide +kernel

private theorem layout_sizes {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data)
    (hn : 120000000 ≤ n) (big : 3*2^(ell n)+2 < radix P n)
    (ht : 120000000*n+6 < radix P n) (hD : modelBits n+3 < radix P n)
    (h0 : s.reg 0 = n) (h5 : s.reg 5 = ell n) :
    ∃ z, Exec P X Y tape (straight layoutSizes) s 10 z ∧ z.mem = s.mem ∧
      (∀ j, j = 43 ∨ j = 46 ∨ 50 ≤ j → z.reg j = s.reg j) ∧ MS.Base n z ∧
      z.reg 44 = 120000000*n+6 ∧ z.reg 45 = ell n ∧ z.reg 47 = modelBits n+3 := by
  have one : 1 < radix P n := by omega
  have five : 5 < radix P n := by omega
  have six : 6 < radix P n := by omega
  have hw : ell n < 2^(ell n) := Nat.lt_two_pow_self
  have le : ell n < radix P n := by omega
  have hc : 120000000 < radix P n := by omega
  have small : 120000000*n < radix P n := by omega
  have eq : modelBits n+3 = 120000000*n*ell n+5 := by rw [modelBits,if_pos hn,Nat.add_assoc]
  rw [eq] at hD
  have cut : 120000000*n*ell n < radix P n := by omega
  refine ⟨_,straight_exec P X Y layoutSizes tape s,rfl,?_,?_⟩
  · intro j hj
    simp only [layoutSizes,calculate,Prim.eval,Data.write,
      show j ≠ 1 by omega,show j ≠ 9 by omega,show j ≠ 45 by omega,
      show j ≠ 2 by omega,show j ≠ 3 by omega,show j ≠ 44 by omega,
      show j ≠ 47 by omega,if_false]
  · simp (config := {decide := true}) only [MS.Base,layoutSizes,calculate,Prim.eval,
      Data.write,Op.eval,if_true,if_false,h0,h5,Nat.zero_mod,Nat.add_zero,eq,
      Nat.mod_eq_of_lt one,Nat.mod_eq_of_lt five,Nat.mod_eq_of_lt six,
      Nat.mod_eq_of_lt le,Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt small,
      Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt cut,Nat.mod_eq_of_lt hD,and_self]

set_option maxHeartbeats 800000 in
private theorem layout_space {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (a w t : ℕ)
    (hn : 0 < n) (fit : after n a w t + t < radix P n) (base : MS.Base n s)
    (ha : s.reg 43 = a) (ht : s.reg 44 = t) (hw : s.reg 45 = w) :
    ∃ z, Exec P X Y tape (straight layoutSpace) s 14 z ∧ z.mem = s.mem ∧
      (∀ j, j ≠ 2 → j ≠ 3 → j ≠ 48 → j ≠ 49 → z.reg j = s.reg j) ∧
      z.reg 48 = after n a w t ∧ z.reg 49 = after n a w t + t := by
  refine ⟨_,straight_exec P X Y layoutSpace tape s,rfl,?_,?_⟩
  · intro j j2 j3 j48 j49
    simp only [layoutSpace,calculate,Prim.eval,Data.write,j2,j3,j48,j49,if_false]
  have size := fit
  unfold after workAddr rankAddr resAddr at size
  have pw := Nat.two_pow_pos w
  have lt := Nat.le_mul_of_pos_right (t+1) (show 0<3*n by omega)
  have c2 : 2 < radix P n := by omega
  have c3 : 3 < radix P n := by omega
  have cn : 3*n < radix P n := by omega
  have ct : t+1 < radix P n := by omega
  have cm : t*(3*n) < radix P n := by omega
  have ck : (t+1)*(3*n) < radix P n := by omega
  have ca : a+t*(3*n) < radix P n := by omega
  have cb : a+t*(3*n)+(t+1)*(3*n) < radix P n := by omega
  have cc : a+t*(3*n)+(t+1)*(3*n)+(t+1)*(3*n) < radix P n := by omega
  have cd : 2*(3*n) < radix P n := by omega
  have ce : a+t*(3*n)+(t+1)*(3*n)+(t+1)*(3*n)+2*(3*n) < radix P n := by omega
  have cw : 2^w < radix P n := by omega
  have cf : a+t*(3*n)+(t+1)*(3*n)+(t+1)*(3*n)+2*(3*n)+2^w < radix P n := by omega
  simp (config := {decide := true}) only [layoutSpace,calculate,Prim.eval,Data.write,
    Op.eval,if_true,if_false,base.1,base.2.1,ha,ht,hw,Nat.shiftLeft_eq,one_mul,
    Nat.mod_eq_of_lt c2,Nat.mod_eq_of_lt c3,Nat.mod_eq_of_lt cn,Nat.mod_eq_of_lt ct,
    Nat.mod_eq_of_lt cm,Nat.mod_eq_of_lt ck,Nat.mod_eq_of_lt ca,Nat.mod_eq_of_lt cb,
    Nat.mod_eq_of_lt cc,Nat.mod_eq_of_lt cd,Nat.mod_eq_of_lt ce,Nat.mod_eq_of_lt cw,
    Nat.mod_eq_of_lt cf,Nat.mod_eq_of_lt size,after,workAddr,rankAddr,resAddr,and_self]

theorem layout_correct {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (a : ℕ)
    (hn : 120000000 ≤ n) (big : 3*2^(ell n)+2 < radix P n)
    (ht : 120000000*n+6 < radix P n) (hD : modelBits n+3 < radix P n)
    (fit : after n a (ell n) (120000000*n+6)+(120000000*n+6) < radix P n)
    (h0 : s.reg 0 = n) (ha : s.reg 43 = a) :
    ∃ u ≤ 20*n, ∃ z, Exec P X Y tape layoutCmd s u z ∧ z.mem = s.mem ∧ MS.Base n z ∧
      z.reg 43 = a ∧ z.reg 44 = 120000000*n+6 ∧ z.reg 45 = ell n ∧ z.reg 46 = s.reg 46 ∧
      z.reg 47 = modelBits n+3 ∧ z.reg 48 = after n a (ell n) (120000000*n+6) ∧
      z.reg 49 = after n a (ell n) (120000000*n+6)+(120000000*n+6) ∧
      ∀ j, 50 ≤ j → z.reg j = s.reg j := by
  let b := calculate P X Y tape s scaleInit
  have one : 1 < radix P n := by omega
  have dbl : n+n < radix P n := by omega
  have b1 : b.reg 1 = 2*n := by
    simp [b,scaleInit,calculate,Prim.eval,Data.write,Op.eval,h0,Nat.mod_eq_of_lt dbl,two_mul]
  have b3 : b.reg 3 = 1 := by
    simp [b,scaleInit,calculate,Prim.eval,Data.write,Nat.mod_eq_of_lt one]
  have bkeep (j : ℕ) (hj : j ≠ 1 ∧ j ≠ 3) : b.reg j = s.reg j := by
    simp only [b,scaleInit,calculate,Prim.eval,Data.write,hj.1,hj.2,if_false]
  have cap : 2^(Nat.clog 2 (2*n))+1 < radix P n := by
    unfold ell at big
    omega
  obtain ⟨c,log,c5,keep,mc⟩ := exec_logSetup P X Y (dropTape tape 2) b b1 b3 cap
  have ck (j : ℕ) (hj : j = 0 ∨ 43 ≤ j) : c.reg j = s.reg j :=
    (keep _ (by omega) (by omega)).trans (bkeep _ (by omega))
  let tail := dropTape (dropTape tape 2) (logTime (2*n))
  obtain ⟨v,sizes,mv,kv,bv,v44,v45,v47⟩ := layout_sizes P X Y tail c hn big ht hD
    ((ck 0 (by decide)).trans h0) c5
  have v43 := (kv 43 (by decide)).trans ((ck 43 (by decide)).trans ha)
  obtain ⟨z,space,mz,kz,z48,z49⟩ := layout_space P X Y (dropTape tail 10) v a _ _
    (by omega) fit bv v43 v44 v45
  have rest (j : ℕ) (hj : j < 2 ∨ j = 9 ∨ 43 ≤ j ∧ j < 48 ∨ 50 ≤ j) :
      z.reg j = v.reg j := kz _ (by omega) (by omega) (by omega) (by omega)
  refine ⟨2+(logTime (2*n)+(10+14)),?_,z,
    .seq (straight_exec P X Y scaleInit tape s) (.seq log (.seq sizes space)),
    mz.trans (mv.trans mc),?_,(rest 43 (by decide)).trans v43,(rest 44 (by decide)).trans v44,
    (rest 45 (by decide)).trans v45,(rest 46 (by decide)).trans
      ((kv 46 (by decide)).trans (ck 46 (by decide))),
    (rest 47 (by decide)).trans v47,z48,z49,?_⟩
  · have le : Nat.clog 2 (2*n) ≤ 2*n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    unfold logTime
    omega
  · exact ⟨(rest 0 (by decide)).trans bv.1,(rest 1 (by decide)).trans bv.2.1,
      (rest 9 (by decide)).trans bv.2.2⟩
  · intro j hj
    exact (rest _ (by omega)).trans ((kv _ (by omega)).trans (ck _ (by omega)))

end XYSort.RAM.WT
end

-- Solutions.ShiftMachine
section
namespace XYSort.RAM.WT
open Carry MS
def ShiftRegs (s : Data) (n a b d w t : ℕ) :=
  s.reg 22 = a ∧ s.reg 23 = b ∧ s.reg 24 = 3*n ∧ s.reg 25 = 2^w ∧
  s.reg 27 = t ∧ s.reg 29 = d

private theorem shift_add (w k x y : ℕ) :
    let u := block w k x + block w k y + carry (k*w) x y
    u % 2^w = block w k (x+y) ∧ u / 2^w = carry ((k+1)*w) x y := by
  have part (v : ℕ) :
      v / 2^(k*w) = block w k v + 2^w*(v / 2^((k+1)*w)) := by
    rw [Nat.succ_mul,Nat.pow_add,← Nat.div_div_eq_div_mul]
    exact (Nat.mod_add_div _ _).symm
  have eq := div_sum (k*w) x y
  rw [part (x+y),part x,part y,div_sum ((k+1)*w),Nat.mul_add,Nat.mul_add] at eq
  have small : block w k (x+y) < 2^w := Nat.mod_lt _ (Nat.two_pow_pos _)
  have form : block w k x + block w k y + carry (k*w) x y =
      block w k (x+y) + 2^w * carry ((k+1)*w) x y := by omega
  dsimp only
  rw [form,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt small,Nat.zero_add]
  exact ⟨rfl,rfl⟩

variable {n a b d t w k j δ : ℕ} {s u : Data} {x : ℕ → ℕ}
private theorem shift_carry_le (i p q : ℕ) : carry i p q ≤ 1 := by
  unfold carry; split <;> decide

private theorem shift_read (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data)
    (reg : ShiftRegs s n a b d w t) (sn : s.reg 0 = n)
    (sj : s.reg 2 = j) (sk : s.reg 4 = k)
    (ha : a+k*(3*n)+j+n < radix P n) (hb : b+k*(3*n)+j < radix P n)
    (hd : d+k < radix P n) (fit : 2*2^w ≤ radix P n)
    (p q : ℕ) (srcA : s.mem (a+k*(3*n)+j) = block w k p)
    (srcB : s.mem (a+k*(3*n)+(n+j)) = block w k q)
    (dig : s.mem (d+k) = block w k δ) :
    ∃ v, Exec P X Y tape (straight shiftRead) s 9 v ∧ v.mem = s.mem ∧
      (∀ i, i < 7 ∨ i = 9 ∨ 12 < i → v.reg i = s.reg i) ∧
      v.reg 8 = block w k q ∧ v.reg 10 = b+k*(3*n)+j ∧
      v.reg 11 = block w k δ ∧ v.reg 12 = block w k p := by
  obtain ⟨ra,rb,rm,_,_,rd⟩ := reg
  have small (v : ℕ) : block w k v < radix P n := by
    have h : block w k v < 2^w := Nat.mod_lt _ (Nat.two_pow_pos _)
    omega
  have f1 : k*(3*n) < radix P n := by omega
  have f2 : k*(3*n)+j < radix P n := by omega
  have f3 : a+k*(3*n)+j < radix P n := by omega
  have eq : a+k*(3*n)+j+n = a+k*(3*n)+(n+j) := by omega
  rw [← eq] at srcB
  refine ⟨_,straight_exec P X Y shiftRead tape s,rfl,?_,?_⟩
  · intro i hi
    simp only [shiftRead,calculate,Prim.eval,Data.write,if_false,show i ≠ 7 by omega,
      show i ≠ 8 by omega,show i ≠ 10 by omega,show i ≠ 11 by omega,show i ≠ 12 by omega]
  · simp (config := {decide := true}) only [shiftRead,calculate,Prim.eval,Data.write,
      Op.eval,if_false,if_true,ra,rb,rm,rd,sn,sj,sk,← Nat.add_assoc,
      Nat.mod_eq_of_lt f1,Nat.mod_eq_of_lt f2,Nat.mod_eq_of_lt f3,
      Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hd,
      srcA,srcB,dig,Nat.mod_eq_of_lt (small _),and_self]

private theorem shift_write (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (p q δ h : ℕ)
    (sn : s.reg 0 = n) (sc : s.reg 6 = carry (k*w) p δ)
    (sq : s.reg 8 = block w k q) (sh : s.reg 10 = h)
    (sd : s.reg 11 = block w k δ) (sp : s.reg 12 = block w k p) (sw : s.reg 25 = 2^w)
    (fit : 2*2^w ≤ radix P n) (fh : h+n < radix P n) :
    ∃ z, Exec P X Y tape (straight shiftWrite) s 7 z ∧
      (∀ i, i < 6 ∨ i = 9 ∨ 12 < i → z.reg i = s.reg i) ∧
      z.reg 6 = carry ((k+1)*w) p δ ∧
      ∀ i, z.mem i = if i = h+n then block w k q else
        if i = h then block w k (p+δ) else s.mem i := by
  have pos := Nat.two_pow_pos w
  have hp : block w k p < 2^w := Nat.mod_lt _ pos
  have hd : block w k δ < 2^w := Nat.mod_lt _ pos
  have hc := shift_carry_le (k*w) p δ
  have h1 : block w k p + block w k δ < radix P n := by omega
  have h2 : block w k p + block w k δ + carry (k*w) p δ < radix P n := by omega
  have h3 : block w k (p+δ) < radix P n :=
    (show block w k (p+δ) < 2^w from Nat.mod_lt _ pos).trans_le (by omega)
  have h4 : carry ((k+1)*w) p δ < radix P n := by
    have := shift_carry_le ((k+1)*w) p δ
    omega
  obtain ⟨mod',div'⟩ := shift_add w k p δ
  refine ⟨_,straight_exec P X Y shiftWrite tape s,?_,?_⟩
  · intro i hi
    simp only [shiftWrite,calculate,Prim.eval,Data.write,Data.store,if_false,
      show i ≠ 6 by omega,show i ≠ 10 by omega,show i ≠ 12 by omega]
  · simp (config := {decide := true}) only [shiftWrite,calculate,Prim.eval,Data.write,
      Data.store,Op.eval,if_false,if_true,sn,sc,sq,sh,sd,sp,sw,mod',div',
      Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2,Nat.mod_eq_of_lt h3,
      Nat.mod_eq_of_lt h4,Nat.mod_eq_of_lt fh,and_self,forall_const]

private def ShiftDone (n b t w δ : ℕ) (x : ℕ → ℕ) (j k : ℕ) (s : Data) : Prop :=
  ∀ q < n, ∀ l < t, q < j ∨ q = j ∧ l < k →
    s.mem (b+l*(3*n)+q) = block w l (x q + δ) ∧
    s.mem (b+l*(3*n)+(n+q)) = block w l (x (n+q))

private theorem shift_distinct {m j k l q : ℕ} (hj : j < m) (hq : q < m)
    (h : j ≠ q ∨ k ≠ l) : k*m+j ≠ l*m+q := by
  intro he
  rcases lt_trichotomy k l with lt|eq|gt
  · have := Nat.mul_le_mul_right m (show k+1 ≤ l from lt)
    rw [Nat.succ_mul] at this
    omega
  · subst k; omega
  · have := Nat.mul_le_mul_right m (show l+1 ≤ k from gt)
    rw [Nat.succ_mul] at this
    omega

private theorem shift_more {z : Data} (hj : j < n)
    (prev : ShiftDone n b t w δ x j k u)
    (mem : ∀ i, z.mem i = if i = b+k*(3*n)+j+n then block w k (x (n+j)) else
        if i = b+k*(3*n)+j then block w k (x j+δ) else u.mem i) :
    ShiftDone n b t w δ x j (k+1) z := by
  intro q hq l hl h
  by_cases both : q = j ∧ l = k
  · obtain ⟨rfl,rfl⟩ := both
    rw [mem,if_neg (by omega),if_pos rfl,mem,if_pos (by omega)]
    exact ⟨rfl,rfl⟩
  have ne (i y : ℕ) (hi : i < 3*n) (hy : y < 3*n) (diff : i ≠ y ∨ l ≠ k) :
      b+l*(3*n)+i ≠ b+k*(3*n)+y := by
    have := shift_distinct hi hy diff
    omega
  rw [mem,mem,show b+k*(3*n)+j+n = b+k*(3*n)+(n+j) by omega,
    if_neg (ne q (n+j) (by omega) (by omega) (by omega)),
    if_neg (ne q j (by omega) (by omega) (by omega)),
    if_neg (ne (n+q) (n+j) (by omega) (by omega) (by omega)),
    if_neg (ne (n+q) j (by omega) (by omega) (by omega))]
  exact prev _ hq _ hl (by omega)

private def ShiftOuter (s : Data) (n b t w δ : ℕ) (x : ℕ → ℕ) (j : ℕ) (u : Data) :=
  Stable s u 21 ∧ Frame s u b (t*(3*n)) ∧ u.reg 5 = 0+t-1 ∧
    ShiftDone n b t w δ x j 0 u

private def ShiftInner (s : Data) (n b t w δ : ℕ) (x : ℕ → ℕ) (j k : ℕ) (u : Data) :=
  Stable s u 21 ∧ Frame s u b (t*(3*n)) ∧ u.reg 2 = 0+j ∧ u.reg 3 = 0+n-1 ∧
    u.reg 6 = carry (k*w) (x j) δ ∧ ShiftDone n b t w δ x j k u

private theorem shift_keep (reg : ShiftRegs s n a b d w t) (keep : Stable s u 21) :
    ShiftRegs u n a b d w t := by
  unfold ShiftRegs
  rw [keep 22 (by decide),keep 23 (by decide),keep 24 (by decide),keep 25 (by decide),
    keep 27 (by decide),keep 29 (by decide)]
  exact reg

set_option maxHeartbeats 550000 in
private theorem shift_step (P : Program) (X Y : Fin n → ℝ)
    (fit : 2*2^w ≤ radix P n) (ad : a+t*(3*n) ≤ d) (db : d+t ≤ b)
    (fb : b+t*(3*n) < radix P n) (base : Base n s) (regs : ShiftRegs s n a b d w t)
    (src : ∀ k < t, ∀ j < 2*n, s.mem (a+k*(3*n)+j) = block w k (x j))
    (digits : ∀ k < t, s.mem (d+k) = block w k δ)
    (j : ℕ) (hj : j < n) (k : ℕ) (hk : k < t) (u : Data)
    (tape : ℕ → Fin (radix P n)) (u4 : u.reg 4 = 0+k)
    (u5 : u.reg 5 = 0+t-1) (u1 : u.reg 1 = 1)
    (inv : ShiftInner s n b t w δ x j k u) :
    ∃ z, Exec P X Y tape shiftCell u 16 z ∧ z.reg 4 = 0+k ∧ z.reg 5 = 0+t-1 ∧
      z.reg 1 = 1 ∧ ShiftInner s n b t w δ x j (k+1) (z.write (radix P n) 4 (0+k+1)) := by
  obtain ⟨keep,fr,u2,u3,u6,prev⟩ := inv
  have cap := Nat.mul_le_mul_right (3*n) (show k+1 ≤ t from hk)
  rw [Nat.succ_mul] at cap
  have un := (keep 0 (by decide)).trans base.1
  have ur := shift_keep regs keep
  obtain ⟨v,read,vm,vk,v8,v10,v11,v12⟩ :=
    shift_read (k := k) (j := j) (δ := δ) P X Y tape u ur un
      (by simpa using u2) (by simpa using u4) (by omega) (by omega) (by omega) fit
      (x j) (x (n+j))
      (by rw [fr _ (Or.inl (by omega)),src _ hk _ (by omega)])
      (by rw [fr _ (Or.inl (by omega)),src _ hk _ (by omega)])
      (by rw [fr _ (Or.inl (by omega)),digits _ hk])
  obtain ⟨z,write,zk,z6,zm⟩ :=
    shift_write P X Y (dropTape tape 9) v (x j) (x (n+j)) δ (b+k*(3*n)+j)
      ((vk 0 (by decide)).trans un) ((vk 6 (by decide)).trans u6) v8 v10 v11 v12
      ((vk 25 (by decide)).trans ur.2.2.2.1) fit (by omega)
  have same (i : ℕ) (hi : i < 6 ∨ i = 9 ∨ 12 < i) : z.reg i = u.reg i :=
    (zk i hi).trans (vk i (by omega))
  refine ⟨z,.seq read write,(same 4 (by decide)).trans u4,(same 5 (by decide)).trans u5,
    (same 1 (by decide)).trans u1,?_,?_,(same 2 (by decide)).trans u2,
    (same 3 (by decide)).trans u3,z6,?_⟩
  · intro i hi
    simp only [Data.write,if_false,show i ≠ 4 by omega,same i (by omega),keep i hi]
  · intro i hi
    change z.mem i = s.mem i
    rw [zm,if_neg (by omega),if_neg (by omega),vm,fr i hi]
  · exact shift_more (z := z) hj prev (by intro i; rw [zm,vm])

private theorem shift_column (P : Program) (X Y : Fin n → ℝ)
    (ht : 0 < t) (fit : 2*2^w ≤ radix P n) (ad : a+t*(3*n) ≤ d) (db : d+t ≤ b)
    (fb : b+t*(3*n) < radix P n) (base : Base n s) (regs : ShiftRegs s n a b d w t)
    (src : ∀ k < t, ∀ j < 2*n, s.mem (a+k*(3*n)+j) = block w k (x j))
    (digits : ∀ k < t, s.mem (d+k) = block w k δ)
    (j : ℕ) (hj : j < n) (u : Data)
    (tape : ℕ → Fin (radix P n)) (u2 : u.reg 2 = 0+j)
    (u3 : u.reg 3 = 0+n-1) (u1 : u.reg 1 = 1)
    (inv : ShiftOuter s n b t w δ x j u) :
    ∃ z, Exec P X Y tape shiftColumn u (2+((16+3)*t+2)) z ∧ z.reg 2 = 0+j ∧
      z.reg 3 = 0+n-1 ∧ z.reg 1 = 1 ∧
      ShiftOuter s n b t w δ x (j+1) (z.write (radix P n) 2 (0+j+1)) := by
  obtain ⟨keep,fr,u5,prev⟩ := inv
  let init : List Prim := [.const 4 0,.const 6 0]
  let v := calculate P X Y tape u init
  have run : Exec P X Y tape (straight init) u 2 v := straight_exec P X Y init tape u
  have start : ShiftInner s n b t w δ x j 0 v := by
    refine ⟨?_,fr,u2,u3,?_,prev⟩
    · intro i hi
      simp only [v,init,calculate,Prim.eval,Data.write,if_false,
        show i ≠ 4 by omega,show i ≠ 6 by omega,keep i hi]
    · simp [v,init,calculate,Prim.eval,Data.write,carry,suffix,Nat.mod_one]
  have v4 : v.reg 4 = 0 := by simp [v,init,calculate,Prim.eval,Data.write]
  obtain ⟨z,inner,_,z5,z1,keep',fr',z2,z3,_,done'⟩ :=
    exec_range P X Y (dropTape tape 2) v shiftCell (ShiftInner s n b t w δ x j) 16
      (cur := 4) (last := 5) (one := 1) (base := 0) (m := t)
      (by decide) (by decide) (by omega) (by omega) v4 u5 u1 start
      (shift_step P X Y fit ad db fb base regs src digits j hj)
  refine ⟨z,.seq run inner,z2,z3,z1,?_,fr',z5,?_⟩
  · intro i hi
    simp only [Data.write,if_false,show i ≠ 2 by omega,keep' i hi]
  · exact fun q hq k hk cond => done' q hq k hk (by omega)

private theorem shift_sub {R m : ℕ} (hm : 0 < m) (h : m < R) :
    (m+R-1) % R = m-1 := by
  rw [show m+R-1 = R+(m-1) by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]

/-- Copy the first two groups of n columns into a fresh array, adding the
shift only to the first group. The reserved third group is left untouched. -/
theorem shift_correct (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (a b d w t δ : ℕ) (x : ℕ → ℕ)
    (hn : 0 < n) (ht : 0 < t) (fit : 2*2^w ≤ radix P n)
    (ad : a+t*(3*n) ≤ d) (db : d+t ≤ b) (fb : b+t*(3*n) < radix P n)
    (base : Base n s) (regs : ShiftRegs s n a b d w t)
    (src : ∀ k < t, ∀ j < 2*n, s.mem (a+k*(3*n)+j) = block w k (x j))
    (digits : ∀ k < t, s.mem (d+k) = block w k δ) :
    ∃ c ≤ 40*n*t, ∃ z, Exec P X Y tape shiftCmd s c z ∧ Base n z ∧ Stable s z 21 ∧
      Frame s z b (t*(3*n)) ∧ ∀ k < t, ∀ j < 2*n,
      z.mem (b+k*(3*n)+j) = block w k (if j < n then x j+δ else x j) := by
  have space := Nat.le_mul_of_pos_left (3*n) ht
  have fn : n < radix P n := by omega
  have ft : t < radix P n := by omega
  let u := calculate P X Y tape s shiftInit
  have init : Exec P X Y tape (straight shiftInit) s 3 u := straight_exec P X Y shiftInit tape s
  have reg : u.reg 2 = 0 ∧ u.reg 3 = 0+n-1 ∧ u.reg 5 = 0+t-1 := by
    simp (config := {decide := true}) only [u,shiftInit,calculate,Prim.eval,Data.write,
      Op.eval,if_false,if_true,base.1,base.2.1,regs.2.2.2.2.1,shift_sub hn fn,
      shift_sub ht ft,Nat.zero_add,Nat.zero_mod,and_self]
  have start : ShiftOuter s n b t w δ x 0 u := by
    refine ⟨?_,fun _ _ => rfl,reg.2.2,?_⟩
    · intro i hi
      simp only [u,shiftInit,calculate,Prim.eval,Data.write,if_false,
        show i ≠ 2 by omega,show i ≠ 3 by omega,show i ≠ 5 by omega]
    · intro q hq l hl cond
      omega
  obtain ⟨z,run,_,_,z1,keep,fr,_,done'⟩ :=
    exec_range P X Y (dropTape tape 3) u shiftColumn (ShiftOuter s n b t w δ x)
      (2+((16+3)*t+2)) (cur := 2) (last := 3) (one := 1) (base := 0) (m := n)
      (by decide) (by decide) (by omega) (by omega) reg.1 reg.2.1 base.2.1 start
      (shift_column P X Y ht fit ad db fb base regs src digits)
  refine ⟨3+((2+((16+3)*t+2)+3)*n+2),?_,z,.seq init run,
    ⟨(keep 0 (by decide)).trans base.1,z1,(keep 9 (by decide)).trans base.2.2⟩,keep,fr,?_⟩
  · have bound := Nat.le_mul_of_pos_right n ht
    rw [Nat.mul_assoc 40,Nat.mul_comm n t] at *
    simp only [Nat.add_mul,Nat.mul_assoc]
    omega
  · intro k hk j hj
    split
    · rename_i lt
      exact (done' j lt k hk (.inl lt)).1
    · rename_i ge
      have sub : j-n < n := by omega
      have cell := (done' _ sub k hk (.inl sub)).2
      rwa [Nat.add_sub_of_le (by omega : n ≤ j)] at cell

end XYSort.RAM.WT
end

-- Solutions.ThirdArray
section
namespace XYSort.RAM.WT
open Carry MS
private def smallExp (w e : ℕ) := if w ≤ e then (e-w)%2+w else e

private theorem small_bound (w e : ℕ) : smallExp w e ≤ w+1 := by
  unfold smallExp
  split <;> omega

private theorem parity (a : ℕ) : 2^a % 3 = 2^(a%2) := by
  have h4 : (2^2)^(a/2) % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  have rem : 2^(a%2) < 3 := by
    rcases Nat.mod_two_eq_zero_or_one a with h|h <;> rw [h] <;> decide
  calc
    _ = 2^(2*(a/2)+a%2) % 3 := by rw [Nat.div_add_mod]
    _ = _ := by
      rw [Nat.pow_add,Nat.pow_mul,Nat.mul_mod,h4,one_mul,Nat.mod_mod,Nat.mod_eq_of_lt rem]

private theorem short_mod (w e : ℕ) : 2^e % (3*2^w) = 2^(smallExp w e) := by
  have h : 2^(smallExp w e) < 3*2^w := by
    have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (small_bound w e)
    rw [Nat.pow_succ] at hle
    have hp := Nat.two_pow_pos w
    omega
  unfold smallExp at h ⊢
  split at *
  next he =>
    rw [if_pos he]
    calc
      _ = (2^w * 2^(e-w)) % (2^w*3) := by
        rw [← Nat.pow_add,Nat.add_sub_of_le he,Nat.mul_comm (2^w)]
      _ = _ := by rw [Nat.mul_mod_mul_left,parity,← Nat.pow_add,Nat.add_comm w]
  next he => rw [if_neg he,Nat.mod_eq_of_lt h]

private theorem third_digit (w D k : ℕ) :
    block w k (thirdShift D) = 2^(smallExp w (D-k*w))/3 := by
  unfold block XYSort.Carry.segment thirdShift
  rw [Nat.div_div_eq_div_mul,Nat.mul_comm 3,← Nat.div_div_eq_div_mul]
  by_cases h : k*w ≤ D
  · have eq : 2^D / 2^(k*w) = 2^(D-k*w) := by
      calc
        _ = (2^(k*w) * 2^(D-k*w)) / 2^(k*w) := by
          rw [← Nat.pow_add,Nat.add_sub_of_le h]
        _ = _ := Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)
    rw [eq,← Nat.mod_mul_right_div_self,short_mod]
  · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) (lt_of_not_ge h)),
      Nat.sub_eq_zero_of_le (by omega)]
    have se : smallExp w 0 = 0 := by unfold smallExp; split <;> omega
    rw [se,Nat.zero_div,Nat.zero_mod]
    rfl

private theorem sub_fit {a b B : ℕ} (h : b ≤ a) (lt : a < B) :
    (a + B - b) % B = a - b := by
  rw [show a+B-b = B+(a-b) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem exponent_exec {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (w D k : ℕ)
    (hw : 0 < w) (hD : D < radix P n) (r2 : s.reg 2 = 0+k) (r4 : s.reg 4 = D/w)
    (rD : s.reg 30 = D) (rW : s.reg 31 = w) :
    ∃ z, Exec P X Y tape thirdExponent s 3 z ∧ z.mem = s.mem ∧
      (∀ j, j ≠ 7 → z.reg j = s.reg j) ∧ z.reg 7 = D-k*w := by
  by_cases h : s.reg 2 ≤ s.reg 4
  · have hk : k*w ≤ D := (Nat.le_div_iff_mul_le hw).mp (by omega)
    refine ⟨_,.ifTrue h (straight_exec P X Y _ (dropTape tape 1) s),rfl,?_,?_⟩
    · intro j hj
      simp only [calculate,Prim.eval,Data.write,hj,if_false]
    · simp (config := {decide := true}) only [calculate,Prim.eval,Data.write,Op.eval,
        if_true,if_false,rD,rW,r2,Nat.zero_add,Nat.mod_eq_of_lt (hk.trans_lt hD),sub_fit hk hD]
  · have hk : ¬ k*w ≤ D := fun he => h (by rw [r2,r4,Nat.zero_add]; exact (Nat.le_div_iff_mul_le hw).mpr he)
    refine ⟨_,.ifFalse h (.prim (.const 7 0)),rfl,?_,?_⟩
    · intro j hj
      simp only [Prim.eval,Data.write,hj,if_false]
    · simp [Prim.eval,Data.write,Nat.sub_eq_zero_of_le (show D ≤ k*w by omega)]

private theorem reduce_exec {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (w e : ℕ)
    (big : 3*2^w+2 < radix P n) (he : e < radix P n)
    (r5 : s.reg 5 = 2) (r7 : s.reg 7 = e) (rW : s.reg 31 = w) :
    ∃ u ≤ 4, ∃ z, Exec P X Y tape thirdReduce s u z ∧ z.mem = s.mem ∧
      (∀ j, j ≠ 7 → z.reg j = s.reg j) ∧ z.reg 7 = smallExp w e := by
  by_cases h : s.reg 31 ≤ s.reg 7
  · have hw : w ≤ e := by omega
    have pw : w < 2^w := Nat.lt_two_pow_self
    have c1 : (e-w)%2 < radix P n := by omega
    have c2 : (e-w)%2+w < radix P n := by omega
    refine ⟨4,le_rfl,_,.ifTrue h (straight_exec P X Y _ (dropTape tape 1) s),rfl,?_,?_⟩
    · intro j hj
      simp only [calculate,Prim.eval,Data.write,hj,if_false]
    · simp (config := {decide := true}) only [smallExp,if_pos hw,calculate,Prim.eval,Data.write,
        Op.eval,if_true,if_false,r5,r7,rW,sub_fit hw he,Nat.mod_eq_of_lt c1,Nat.mod_eq_of_lt c2]
  · exact ⟨2,by decide,s,.ifFalse h .skip,rfl,fun _ _ => rfl,
      by rw [smallExp,if_neg (show ¬ w ≤ e by omega),r7]⟩

private theorem third_step {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (d w D k : ℕ)
    (hw : 0 < w) (fit : d+k < radix P n) (big : 3*2^w+2 < radix P n)
    (hD : D < radix P n) (r1 : s.reg 1 = 1) (r2 : s.reg 2 = 0+k) (r4 : s.reg 4 = D/w)
    (r5 : s.reg 5 = 2) (r6 : s.reg 6 = 3) (rd : s.reg 29 = d)
    (rD : s.reg 30 = D) (rW : s.reg 31 = w) :
    ∃ u ≤ 11, ∃ z, Exec P X Y tape thirdStep s u z ∧
      (∀ j, j < 7 ∨ j = 9 ∨ 11 < j → z.reg j = s.reg j) ∧
      ∀ p, z.mem p = if p = d+k then block w k (thirdShift D) else s.mem p := by
  obtain ⟨b,run,mb,kb,b7⟩ := exponent_exec P X Y tape s w D k hw hD r2 r4 rD rW
  obtain ⟨v,hv,c,rc,mc,kc,c7⟩ :=
    reduce_exec P X Y (dropTape tape 3) b w (D-k*w) big (by omega)
      ((kb 5 (by decide)).trans r5) b7 ((kb 31 (by decide)).trans rW)
  refine ⟨3+(v+4),by omega,_,.seq run (.seq rc
    (straight_exec P X Y thirdWrite (dropTape (dropTape tape 3) v) c)),?_,?_⟩
  · intro j hj
    have hj7 : j ≠ 7 := by omega
    simp only [thirdWrite,calculate,Prim.eval,Data.write,Data.store,
      show j ≠ 8 by omega,show j ≠ 10 by omega,show j ≠ 11 by omega,if_false,kc j hj7,kb j hj7]
  intro p
  have c1 := (kc 1 (by decide)).trans ((kb 1 (by decide)).trans r1)
  have c2 := (kc 2 (by decide)).trans ((kb 2 (by decide)).trans r2)
  have c6 := (kc 6 (by decide)).trans ((kb 6 (by decide)).trans r6)
  have c29 := (kc 29 (by decide)).trans ((kb 29 (by decide)).trans rd)
  have cap := Nat.pow_le_pow_right (by decide : 0 < 2) (small_bound w (D-k*w))
  rw [Nat.pow_succ] at cap
  have pw := Nat.two_pow_pos w
  have c8 : 2^(smallExp w (D-k*w)) < radix P n := by omega
  have c10 := (Nat.div_le_self (2^(smallExp w (D-k*w))) 3).trans_lt c8
  simp (config := {decide := true}) only [thirdWrite,calculate,Prim.eval,Data.write,
    Data.store,Op.eval,if_true,if_false,c1,c2,c6,c7,c29,Nat.zero_add,Nat.shiftLeft_eq,
    one_mul,Nat.mod_eq_of_lt c8,Nat.mod_eq_of_lt c10,Nat.mod_eq_of_lt fit,third_digit,mc,mb]

set_option maxHeartbeats 800000 in
theorem third_correct {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (d w t D : ℕ)
    (hw : 0 < w) (ht : 0 < t) (fit : d+t < radix P n) (big : 3*2^w+2 < radix P n)
    (hD : D < radix P n) (base : Base n s) (_rw' : s.reg 25 = 2^w) (rt : s.reg 27 = t)
    (rd : s.reg 29 = d) (rD : s.reg 30 = D) (rW : s.reg 31 = w) :
    ∃ u ≤ 30*t, ∃ z, Exec P X Y tape thirdCmd s u z ∧ Stable s z 21 ∧
      Frame s z d t ∧ ∀ k < t, z.mem (d+k) = block w k (thirdShift D) := by
  let I := fun (i : ℕ) (b : Data) =>
    Stable s b 21 ∧ Frame s b d t ∧ b.reg 4 = D/w ∧ b.reg 5 = 2 ∧ b.reg 6 = 3 ∧
    ∀ k < i, b.mem (d+k) = block w k (thirdShift D)
  have init : ∃ b, Exec P X Y tape (straight thirdSetup) s 5 b ∧ I 0 b ∧
      b.reg 2 = 0 ∧ b.reg 3 = 0+t-1 ∧ b.reg 1 = 1 := by
    have h3 := sub_fit ht (show t < radix P n by omega)
    have h4 := (Nat.div_le_self D w).trans_lt hD
    have pw := Nat.two_pow_pos w
    have h5 : 2 < radix P n := by omega
    have h6 : 3 < radix P n := by omega
    refine ⟨_,straight_exec P X Y thirdSetup tape s,
      ⟨?_,fun _ _ => rfl,?_,?_,?_,fun _ hk => (Nat.not_lt_zero _ hk).elim⟩,?_⟩
    · intro j hj
      simp only [thirdSetup,calculate,Prim.eval,Data.write,show j ≠ 2 by omega,
        show j ≠ 3 by omega,show j ≠ 4 by omega,show j ≠ 5 by omega,show j ≠ 6 by omega,
        if_false]
    · simp (config := {decide := true}) only [thirdSetup,calculate,Prim.eval,Data.write,
        Op.eval,if_true,if_false,rD,rW,Nat.mod_eq_of_lt h4]
    · exact Nat.mod_eq_of_lt h5
    · exact Nat.mod_eq_of_lt h6
    · simp (config := {decide := true}) only [thirdSetup,calculate,Prim.eval,Data.write,
        Op.eval,if_true,if_false,rt,base.2.1,Nat.zero_add,Nat.zero_mod,h3,and_self]
  obtain ⟨b,run,hI,b2,b3,b1⟩ := init
  have step (i : ℕ) (hi : i < t) (c : Data) (v : ℕ → Fin (radix P n))
      (c2 : c.reg 2 = 0+i) (c3 : c.reg 3 = 0+t-1) (c1 : c.reg 1 = 1)
      (inv : I i c) :
      ∃ u e, Exec P X Y v thirdStep c u e ∧ 0 ≤ u ∧ u ≤ 11 ∧
        e.reg 2 = 0+i ∧ e.reg 3 = 0+t-1 ∧ e.reg 1 = 1 ∧
        I (i+1) (e.write (radix P n) 2 (0+i+1)) := by
    obtain ⟨sc,fc,c4,c5,c6,prev⟩ := inv
    obtain ⟨u,hu,e,step,keep,mem⟩ := third_step P X Y v c d w D i hw (by omega) big hD c1 c2
      c4 c5 c6 ((sc 29 (by decide)).trans rd) ((sc 30 (by decide)).trans rD)
      ((sc 31 (by decide)).trans rW)
    refine ⟨u,e,step,Nat.zero_le _,hu,(keep 2 (by decide)).trans c2,
      (keep 3 (by decide)).trans c3,(keep 1 (by decide)).trans c1,?_,?_,
      (keep 4 (by decide)).trans c4,(keep 5 (by decide)).trans c5,
      (keep 6 (by decide)).trans c6,?_⟩
    · intro j hj
      simp only [Data.write,show j ≠ 2 by omega,if_false,keep j (by omega),sc j hj]
    · intro p hp
      change e.mem p = _
      rw [mem,if_neg (by omega),fc p hp]
    · intro j hj
      change e.mem _ = _
      rw [mem]
      by_cases he : j = i
      · subst j
        rw [if_pos rfl]
      · rw [if_neg (by omega),prev j (by omega)]
  obtain ⟨u,z,loop,_,ct,_,_,_,sz,fz,_,_,_,ids⟩ :=
    exec_range_bounds P X Y (dropTape tape 5) b thirdStep I (fun _ => 0) (fun _ => 11)
      (cur := 2) (last := 3) (one := 1) (base := 0) (m := t)
      (by decide) (by decide) (by omega) (by omega) b2 b3 b1 hI step
  rw [rangeCost_const] at ct
  exact ⟨5+u,by omega,z,.seq run loop,sz,fz,ids⟩

end XYSort.RAM.WT
end

-- Solutions.MakeShift
section
namespace XYSort.RAM.WT
open MS
private theorem makeShift_setup {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (a b d w t D : ℕ)
    (ht : 0<t) (big : 3*2^w+2 < radix P n) (hD : D < radix P n)
    (ad : a+t*(3*n) ≤ d) (db : d+t ≤ b) (fb : b+t*(3*n) < radix P n)
    (base : Base n s) (ra : s.reg 43=a) (rt : s.reg 44=t) (rw' : s.reg 45=w)
    (rD : s.reg 47=D) (rd : s.reg 48=d) (rb : s.reg 49=b) :
    ∃ u, Exec P X Y tape (straight makeShiftSetup) s 9 u ∧ u.mem = s.mem ∧
      Stable s u 32 ∧ ShiftRegs u n a b d w t ∧ u.reg 30 = D ∧ u.reg 31 = w := by
  have cap := Nat.le_mul_of_pos_left (3*n) ht
  have low : w < 2^w := Nat.lt_two_pow_self
  have fa : a < radix P n := by omega
  have fb' : b < radix P n := by omega
  have fd : d < radix P n := by omega
  have f3 : 3 < radix P n := by omega
  have fm : 3*n < radix P n := by omega
  have ft : t < radix P n := by omega
  have fw : w < radix P n := by omega
  have fp : 2^w < radix P n := by omega
  refine ⟨_,straight_exec P X Y makeShiftSetup tape s,rfl,?_,?_⟩
  · intro j hj
    simp only [makeShiftSetup,calculate,Prim.eval,Data.write,if_false,
      show j ≠ 22 by omega,show j ≠ 23 by omega,show j ≠ 24 by omega,
      show j ≠ 25 by omega,show j ≠ 27 by omega,show j ≠ 29 by omega,
      show j ≠ 30 by omega,show j ≠ 31 by omega]
  · simp (config := {decide := true}) only [ShiftRegs,makeShiftSetup,calculate,Prim.eval,
      Op.eval,Data.write,if_true,if_false,base.1,base.2.1,base.2.2,ra,rt,rw',rD,rd,rb,
      Nat.shiftLeft_eq,one_mul,Nat.add_zero,Nat.mod_eq_of_lt fa,Nat.mod_eq_of_lt fb',
      Nat.mod_eq_of_lt fd,Nat.mod_eq_of_lt f3,Nat.mod_eq_of_lt fm,Nat.mod_eq_of_lt ft,
      Nat.mod_eq_of_lt fw,Nat.mod_eq_of_lt fp,Nat.mod_eq_of_lt hD,and_self]

theorem makeShift_correct {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (a b d w t D : ℕ) (x : ℕ → ℕ)
    (hn : 0<n) (ht : 0<t) (hw : 0<w) (big : 3*2^w+2 < radix P n)
    (hD : D < radix P n) (ad : a+t*(3*n) ≤ d) (db : d+t ≤ b)
    (fb : b+t*(3*n) < radix P n) (base : Base n s)
    (ra : s.reg 43=a) (rt : s.reg 44=t) (rw' : s.reg 45=w)
    (rD : s.reg 47=D) (rd : s.reg 48=d) (rb : s.reg 49=b)
    (src : Source s n a w t x) :
    ∃ c ≤ 100*n*t, ∃ z, Exec P X Y tape makeShiftCmd s c z ∧
      Stable s z 32 ∧ Frame s z d (b+t*(3*n)-d) ∧
      Source z n b w t (fun j => if j < n then x j + thirdShift D else x j) := by
  obtain ⟨u,setup,um,us,reg,u30,u31⟩ :=
    makeShift_setup P X Y tape s a b d w t D ht big hD ad db fb base ra rt rw' rD rd rb
  have ub := Base.stays base us
  have u27 := reg.2.2.2.2.1
  have u29 := reg.2.2.2.2.2
  obtain ⟨l,hl,v,third,vs,vf,dig⟩ :=
    third_correct P X Y (dropTape tape 9) u d w t D hw ht (by omega) big hD ub reg.2.2.2.1 u27 u29 u30 u31
  have vr : ShiftRegs v n a b d w t := by
    unfold ShiftRegs
    rw [vs 22 (by decide),vs 23 (by decide),vs 24 (by decide),vs 25 (by decide),
      vs 27 (by decide),vs 29 (by decide)]
    exact reg
  have src' : Source v n a w t x := by
    intro k hk j hj
    have cap := Nat.mul_le_mul_right (3*n) (show k+1 ≤ t from hk)
    rw [Nat.succ_mul] at cap
    rw [vf _ (Or.inl (by omega)),um,src k hk j hj]
  have pos := Nat.two_pow_pos w
  obtain ⟨c,hc,z,shift,_,zs,zf,out⟩ :=
    shift_correct P X Y (dropTape (dropTape tape 9) l) v a b d w t (thirdShift D) x
      hn ht (by omega) ad db fb (Base.stays ub vs) vr src' dig
  refine ⟨9+(l+c),?_,z,.seq setup (.seq third shift),?_,?_,out⟩
  · have cap := Nat.le_mul_of_pos_left t hn
    rw [Nat.mul_assoc 40] at hc
    rw [Nat.mul_assoc 100]
    omega
  · exact fun j hj => (zs j (by omega)).trans ((vs j (by omega)).trans (us j hj))
  · intro j hj
    rw [zf j (by omega),vf j (by omega),um]

end XYSort.RAM.WT
end

-- Solutions.DualBuild
section
namespace XYSort.RAM.WT
open MS
theorem start_le (n a w t : ℕ) : a+t*(3*n) ≤ after n a w t := by
  unfold after workAddr rankAddr resAddr
  have := Nat.two_pow_pos w
  omega

theorem dual_correct {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (a b w t q D : ℕ) (x : ℕ → ℕ)
    (hn : 0<n) (ht : 0<t) (hw : 0<w) (hq : 0<q)
    (big : 3*2^w+2 < radix P n) (hD : D < radix P n) (prod : q*2^w < radix P n)
    (hb : after n a w t+t ≤ b) (fit : after n b w t < radix P n)
    (base : MS.Base n s) (ra : s.reg 43=a) (rt : s.reg 44=t) (rw' : s.reg 45=w)
    (rq : s.reg 46=q) (rD : s.reg 47=D) (rd : s.reg 48=after n a w t) (rb : s.reg 49=b)
    (src : Source s n a w t x) (hx : ∀ j < 2*n, shiftRows n D x j < 2^(t*w)) :
    ∃ u ≤ 1600*(t+1)*(3*n+2^w+1), ∃ z, Exec P X Y tape dualCmd s u z ∧
      Stable s z 37 ∧ Frame s z a (after n b w t - a) ∧
      Built z n a w t q x ∧ Built z n b w t q (shiftRows n D x) := by
  have s1 := start_le n a w t
  have s2 := start_le n b w t
  have orig (j : ℕ) (hj : j < 2*n) : x j < 2^(t*w) := by
    specialize hx j hj
    unfold shiftRows at hx
    split at hx <;> omega
  obtain ⟨u,hu,y,ey,sy,fy,iy⟩ := index_correct P X Y tape s 43 a w t q x hn (by decide)
    ht hw hq (by omega) prod base ra rt rw' rq src orig
  obtain ⟨v,hv,c,ec,sc,fc,src'⟩ := makeShift_correct P X Y (dropTape tape u)
    y a b (after n a w t) w t D x hn ht hw big hD s1 hb (by omega)
    (Base.stays base sy) ((sy 43 (by decide)).trans ra) ((sy 44 (by decide)).trans rt)
    ((sy 45 (by decide)).trans rw') ((sy 47 (by decide)).trans rD)
    ((sy 48 (by decide)).trans rd) ((sy 49 (by decide)).trans rb) iy.source
  have kept (k : ℕ) (hk : 37<k) : c.reg k = s.reg k :=
    (sc k (by omega)).trans (sy k (by omega))
  obtain ⟨l,hl,z,ez,sz,fz,iz⟩ := index_correct P X Y (dropTape (dropTape tape u) v) c 49 b w t q
    (shiftRows n D x) hn (by decide) ht hw hq fit prod (Base.stays (Base.stays base sy) sc)
    ((kept 49 (by decide)).trans rb) ((kept 44 (by decide)).trans rt)
    ((kept 45 (by decide)).trans rw') ((kept 46 (by decide)).trans rq) src' hx
  refine ⟨u+(v+l),?_,z,.seq ey (.seq ec ez),?_,?_,iy.frame ?_,iz⟩
  · have pp := Nat.two_pow_pos w
    have le := Nat.mul_le_mul (show t ≤ t+1 by omega) (show n ≤ 3*n+2^w+1 by omega)
    rw [Nat.mul_comm t n] at le
    rw [Nat.mul_assoc 100] at hv
    rw [Nat.mul_assoc 720] at hu hl
    rw [Nat.mul_assoc 1600]
    omega
  · intro j hj
    exact (sz j hj).trans ((sc j (by omega)).trans (sy j hj))
  · intro i hi
    rw [fz i (by omega),fc i (by omega),fy i (by omega)]
  · intro i hi
    rw [fz i (by omega),fc i (by omega)]

set_option maxRecDepth 8192 in
theorem dual_safe : ClockSafe dualCmd := by unfold ClockSafe; decide +kernel

set_option maxRecDepth 8192 in
theorem dual_det : ClockDeterministic dualCmd := by unfold ClockDeterministic; decide +kernel

def nextFree (n a : ℕ) := after n (second n a) (ell n) (blocks n)

theorem width {n : ℕ} (hn : 120000000 ≤ n) :
    0 < ell n ∧ 2^ell n < 4*n ∧ modelBits n + 3 < blocks n*ell n := by
  have hn' : 1 < 2*n := by omega
  have he : 0 < ell n := Nat.clog_pos (by decide) hn'
  refine ⟨he,?_,?_⟩
  · have h := Nat.pow_pred_clog_lt_self (by decide : 1<2) hn'
    rw [show ell n=(ell n).pred+1 from (Nat.succ_pred_eq_of_pos he).symm,pow_succ]
    unfold ell
    omega
  · unfold modelBits blocks
    rw [if_pos hn, Nat.add_mul]
    omega

theorem dual_cost {n : ℕ} (hn : 120000000 ≤ n) :
    20*n + 1600*(blocks n+1)*(3*n+2^ell n+1) ≤ 2000000000000*n^2 := by
  have pow := (width hn).2.1
  have le := Nat.mul_le_mul (show blocks n+1 ≤ 120000001*n by unfold blocks; omega)
    (show 3*n+2^ell n+1 ≤ 8*n by omega)
  have nl : n ≤ n^2 := Nat.le_self_pow (by decide) _
  rw [Nat.mul_assoc 1600]
  rw [show 120000001*n*(8*n)=960000008*n^2 by ring] at le
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ nl) (Nat.mul_le_mul_left _ le)).trans (by rw [← Nat.mul_assoc,← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by decide))

theorem dual_space {n a : ℕ} (hn : 120000000 ≤ n) :
    nextFree n a ≤ a + 3000000000*n^2 := by
  have pow := (width hn).2.1
  have nl : n ≤ n^2 := Nat.le_self_pow (by decide) _
  have el : blocks n*(3*n) ≤ 360000003*n^2 := by
    unfold blocks
    rw [show (120000000*n+6)*(3*n) = 360000000*n^2+18*n by ring]
    have e : 6*n ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have el' := Nat.succ_mul (blocks n) (3*n)
  unfold nextFree second after workAddr rankAddr resAddr
  have bl : blocks n ≤ 120000001*n := by unfold blocks; omega
  change (blocks n+1)*(3*n) = _ at el'
  omega

end XYSort.RAM.WT
end

-- Solutions.ModelSpace
section
namespace XYSort.RAM.WT
structure Fits (P : Program) (n a q : ℕ) : Prop where
  big : 3*2^ell n+2 < radix P n
  t : blocks n < radix P n
  d : modelBits n+3 < radix P n
  first : after n a (ell n) (blocks n) < radix P n
  b : second n a < radix P n
  last : nextFree n a < radix P n
  prod : q*2^ell n < radix P n
  twice : 2*q+2 < radix P n

theorem model_space {n a q : ℕ} {P : Program} (hn : 120000000 ≤ n) (hf : 70 ≤ P.factor)
    (ha : a ≤ n^5) (small : q ≤ n^60) : Fits P n a q := by
  have h1 : 1 ≤ n := by omega
  have sz := (width hn).2.1
  have h := radix_power_lt P n (a := 70) (by omega)
  have h25 : 3000000000*n^2 ≤ n^5 := by
    rw [show 5=3+2 by decide,Nat.pow_add]
    exact Nat.mul_le_mul_right _ ((show 3000000000 ≤ 2000^3 by decide).trans
      (Nat.pow_le_pow_left (by omega : 2000 ≤ n) 3))
  have h5 : 2*n^5 ≤ n^70 := by
    rw [show 70=65+5 by decide,Nat.pow_add]
    exact Nat.mul_le_mul_right _ ((show 2 ≤ n by omega).trans (Nat.le_self_pow (by decide) _))
  have h2 : n ≤ n^2 := Nat.le_self_pow (by decide) _
  have h60 : 4*n^60 ≤ n^70 := by
    rw [show 70=10+60 by decide,Nat.pow_add]
    exact Nat.mul_le_mul_right _ ((show 4 ≤ n by omega).trans (Nat.le_self_pow (by decide) _))
  have nn : n ≤ n^60 := Nat.le_self_pow (by decide) _
  have last := dual_space (a := a) hn
  have fr := start_le n (second n a) (ell n) (blocks n)
  have f : second n a ≤ nextFree n a := (Nat.le_add_right _ _).trans fr
  have front : after n a (ell n) (blocks n) + blocks n ≤ nextFree n a := f
  have bd : modelBits n+3 < n^5 := by
    have el : ell n ≤ 4*n := le_trans (Nat.lt_two_pow_self.le) sz.le
    have lm := Nat.mul_le_mul_left (120000000*n) el
    rw [show 120000000*n*(4*n)=480000000*n^2 by ring] at lm
    rw [modelBits,if_pos hn]
    omega
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,?_,by omega⟩
  refine (Nat.mul_le_mul small sz.le).trans_lt (lt_of_le_of_lt ?_ h)
  rw [show 70=60+10 by decide,Nat.pow_add]
  apply Nat.mul_le_mul_left
  rw [show 10=9+1 by decide,Nat.pow_succ]
  exact Nat.mul_le_mul_right _ ((show 4 ≤ n by omega).trans (Nat.le_self_pow (by decide) _))

end XYSort.RAM.WT
end

-- Solutions.ModelIndex
section
namespace XYSort.RAM.WT
open MS
theorem model_safe : ClockSafe modelCmd := by
  change (layoutCmd.clockSafe && dualCmd.clockSafe) = true
  exact Bool.and_eq_true_iff.mpr ⟨layout_safe,dual_safe⟩

theorem model_det : ClockDeterministic modelCmd := by
  change (layoutCmd.clockDeterministic && dualCmd.clockDeterministic) = true
  exact Bool.and_eq_true_iff.mpr ⟨layout_det,dual_det⟩

theorem model_correct {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (a q : ℕ) (x : ℕ → ℕ)
    (hn : 120000000 ≤ n) (hf : 70 ≤ P.factor) (ha : a ≤ n^5)
    (hq : 0 < q) (small : q ≤ n^60) (h0 : s.reg 0 = n) (ra : s.reg 43 = a)
    (rq : s.reg 46 = q) (src : Source s n a (ell n) (blocks n) x)
    (hx : ∀ j < 2*n, x j < 2^(modelBits n)) :
    ∃ u ≤ 2000000000000*n^2, ∃ z, Exec P X Y tape modelCmd s u z ∧
      Frame s z a (nextFree n a-a) ∧ MS.Base n z ∧ z.reg 43 = a ∧ z.reg 44 = blocks n ∧
      z.reg 45 = ell n ∧ z.reg 46 = q ∧ z.reg 47 = modelBits n+3 ∧ z.reg 49 = second n a ∧
      Built z n a (ell n) (blocks n) q x ∧
      Built z n (second n a) (ell n) (blocks n) q (shiftRows n (modelBits n+3) x) := by
  have cap := model_space hn hf ha small
  obtain ⟨hw,_,bit⟩ := width hn
  have sh (j : ℕ) (hj : j < 2*n) :
      shiftRows n (modelBits n+3) x j < 2^(blocks n*ell n) := by
    apply lt_trans _ (Nat.pow_lt_pow_right (by decide : 1 < 2) bit)
    unfold shiftRows
    split
    · exact shifted_fits (hx j hj)
    · exact lt_trans (hx j hj) (Nat.pow_lt_pow_right (by decide) (by omega))
  obtain ⟨u,hu,y,setup,mem,base,y43,y44,y45,y46,y47,y48,y49,_⟩ :=
    layout_correct P X Y tape s a hn cap.big cap.t cap.d cap.b h0 ra
  have sy : Source y n a (ell n) (blocks n) x := by
    unfold Source
    rw [mem]
    exact src
  have yq := y46.trans rq
  obtain ⟨v,hv,z,run,keep,fr,first,last⟩ :=
    dual_correct P X Y (dropTape tape u) y a (second n a) (ell n) (blocks n) q (modelBits n+3)
      x (by omega) (by unfold blocks; omega) hw hq cap.big cap.d cap.prod le_rfl cap.last
      base y43 y44 y45 yq y47 y48 y49 sy sh
  exact ⟨u+v,(Nat.add_le_add hu hv).trans (dual_cost hn),z,.seq setup run,
    fun j hj => (fr j hj).trans (congrFun mem j),Base.stays base keep,
    (keep 43 (by decide)).trans y43,(keep 44 (by decide)).trans y44,
    (keep 45 (by decide)).trans y45,(keep 46 (by decide)).trans yq,
    (keep 47 (by decide)).trans y47,(keep 49 (by decide)).trans y49,first,last⟩

end XYSort.RAM.WT
end

-- Solutions.PrimeFill
section
namespace XYSort.RAM.WT
theorem primeFill_safe : ClockSafe primeFill := by rfl

private theorem primeFillIndex_lt {n : ℕ} (i : Fin 40) (j : Fin n) :
    i.val*n+j.val < 40*n := by
  have h := Nat.mul_le_mul_right n (show i.val+1 ≤ 40 from i.isLt)
  rw [Nat.succ_mul] at h
  omega

/-- The first five instructions initialize the loop. The outer guard, inner
guard and clock decrement precede each random read, with stride seven. -/
def primeFillPos (n : ℕ) : (Fin 40 × Fin n) ↪ Fin (500*n) where
  toFun x := ⟨7*(x.1.val*n+x.2.val)+8,by
    have h := primeFillIndex_lt x.1 x.2
    omega⟩
  inj' := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    have e : 7*(i.val*n+j.val)+8 = 7*(k.val*n+l.val)+8 := congrArg Fin.val h
    have eq : j.val+i.val*n = l.val+k.val*n := by omega
    have hn : 0 < n := by omega
    have q := congrArg (fun v : ℕ => v / n) eq
    have r := congrArg (fun v : ℕ => v % n) eq
    simp only [Nat.add_mul_div_right _ _ hn,Nat.div_eq_of_lt j.isLt,
      Nat.div_eq_of_lt l.isLt,zero_add] at q
    simp only [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt j.isLt,
      Nat.mod_eq_of_lt l.isLt] at r
    exact Prod.ext (Fin.ext q) (Fin.ext r)

variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
private theorem primeFillLoop (tape : ℕ → Fin (radix P n)) (s : Data) {a m : ℕ}
    (ha : 0 < a) (fit : a+m < radix P n) (ptr : s.reg 2 = a)
    (last : s.reg 3 = a+m-1) (inc : s.reg 1 = 1) (one : s.reg 42 = 1)
    (fuel : m < s.reg 41) (space : s.reg 41+1 < radix P n) :
    ∃ z, Exec P X Y tape (clockLoop 2 3 primeFillBody) s (7*m+7) z ∧
      (∀ j, j ≠ 2 → j ≠ 4 → j ≠ 41 → j ≠ 42 → z.reg j = s.reg j) ∧
      z.reg 41 + m = s.reg 41 ∧ MS.Frame s z a m ∧
      ∀ i < m, z.mem (a+i) = (tape (7*i+3)).val := by
  induction m generalizing a s tape with
  | zero =>
    let z := s.write (radix P n) 42 (s.reg 41+s.reg 42)
    have exit : ¬ z.reg 42 ≤ z.reg 41 := by
      change ¬ (s.reg 41+s.reg 42) % radix P n ≤ s.reg 41
      rw [one,Nat.mod_eq_of_lt space]
      omega
    exact ⟨z,.whileTrue (by omega) (.ifFalse (by omega) (.prim (.bin 42 .add 41 42)))
      (.whileFalse exit),fun _ _ _ _ h => if_neg h,rfl,fun _ _ => rfl,
      fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ m ih =>
    let d := s.write (radix P n) 41 (s.reg 41+radix P n-s.reg 42)
    let w := tape 3
    let r := ((d.write (radix P n) 4 w.val).store 2 4).write (radix P n) 2 (s.reg 2 + s.reg 1)
    have reg (j : ℕ) (h2 : j ≠ 2) (h4 : j ≠ 4) (h41 : j ≠ 41) :
        r.reg j = s.reg j := by
      simp [r,d,Data.write,Data.store,h2,h4,h41]
    have mem (i : ℕ) : r.mem i = if i = a then w.val else s.mem i := by
      simp [r,d,Data.write,Data.store,ptr,Nat.mod_eq_of_lt w.isLt]
    have r41 : r.reg 41 = s.reg 41 - 1 := by
      change (s.reg 41+radix P n-s.reg 42) % radix P n = _
      rw [show s.reg 41+radix P n-s.reg 42 = radix P n+(s.reg 41-1) by omega,
        Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
    have r2 : r.reg 2 = a+1 := by
      change (s.reg 2 + s.reg 1) % radix P n = _
      rw [ptr,inc,Nat.mod_eq_of_lt (by omega)]
    have r3 : r.reg 3 = a+1+m-1 := by
      rw [reg 3 (by decide) (by decide) (by decide)]
      omega
    obtain ⟨z,loop,rest,spent,outside,inside⟩ := ih (dropTape tape 7) r (Nat.succ_pos a)
      (by omega) r2 r3 inc one (by omega) (by omega)
    refine ⟨z,?_,fun j hj hk hl hm => (rest j hj hk hl hm).trans (reg j hj hk hl),
      by omega,?_,?_⟩
    · rw [show 7*(m+1)+7 = 1+(1+(1+3))+1+(7*m+7) by omega]
      exact .whileTrue (by omega) (.ifTrue (by omega) (.seq (.prim (.bin 41 .sub 41 42))
        (.seq (.prim (.random 4)) (.seq (.prim (.store 2 4)) (.prim (.bin 2 .add 2 1)))))) loop
    · intro i hi
      rw [outside i (by omega),mem,if_neg (by omega)]
    · intro i hi
      cases i with
      | zero =>
        rw [Nat.add_zero,outside a (by omega),mem,if_pos rfl]
      | succ i =>
        rw [show a+i.succ = a+1+i by omega,inside i (by omega),dropTape,
          show 7+(7*i+3) = 7*i.succ+3 by omega]

/-- At fixed tape positions independent of data, read the n trials for
each of forty groups. The exact instruction count includes clock reset. -/
theorem primeFill_correct (tape : ℕ → Fin (radix P n)) (s : Data) (a : ℕ)
    (hn : 0 < n) (ha : 0 < a) (fit : a+40*n < radix P n) (base : MS.Base n s)
    (addr : s.reg 50 = a) (one : s.reg 42 = 1) (fuel : 40*n < s.reg 41)
    (space : s.reg 41+1 < radix P n) :
    ∃ z, Exec P X Y tape (clockCore primeFill) s (280*n+13) z ∧ MS.Base n z ∧
      (∀ j, 39 < j → j ≠ 41 → z.reg j = s.reg j) ∧ z.reg 42 = 1 ∧
      z.reg 41 + 40*n = s.reg 41 ∧ MS.Frame s z a (40*n) ∧
      ∀ (i : Fin 40) (j : Fin n), z.mem (a+i.val*n+j.val) =
        (tape (primeFillPos n (i,j)).val).val := by
  let b := calculate P X Y tape s primeFillInit
  have setup : Exec P X Y tape (clockCore (straight primeFillInit)) s 5 b :=
    straight_exec P X Y primeFillInit tape s
  have ptr : b.reg 2 = a := by
    simp [b,primeFillInit,calculate,Prim.eval,Data.write,Op.eval,addr,base.2.2,
      Nat.mod_eq_of_lt (by omega : a < radix P n)]
  have last : b.reg 3 = a+40*n-1 := by
    have add : a+40*n+radix P n-1 = radix P n + (a+40*n-1) := by omega
    simp [b,primeFillInit,calculate,Prim.eval,Data.write,Op.eval,addr,base.1,base.2.1,base.2.2,
      Nat.mod_eq_of_lt (by omega : a < radix P n),
      Nat.mod_eq_of_lt (by omega : 40 < radix P n),
      Nat.mod_eq_of_lt (by omega : 40*n < radix P n),Nat.mod_eq_of_lt fit,add,
      Nat.add_mod_left,Nat.mod_eq_of_lt (by omega : a+40*n-1 < radix P n)]
  obtain ⟨y,loop,keep,spent,frame,inside⟩ :=
    primeFillLoop P X Y (dropTape tape 5) b ha fit ptr last base.2.1 one fuel space
  let z := y.write (radix P n) 42 1
  have reset : Exec P X Y (dropTape (dropTape tape 5) (7*(40*n)+7)) (.const 42 1) y 1 z :=
    .prim _
  have z42 : z.reg 42 = 1 := Nat.mod_eq_of_lt (by omega)
  have same (j : ℕ) (h2 : j ≠ 2) (h3 : j ≠ 3) (h4 : j ≠ 4) (h41 : j ≠ 41) :
      z.reg j = s.reg j := by
    by_cases h42 : j = 42
    · subst j; exact z42.trans one.symm
    have eq : z.reg j = y.reg j := if_neg h42
    rw [eq,keep j h2 h4 h41 h42]
    simp [b,primeFillInit,calculate,Prim.eval,Data.write,h2,h3]
  refine ⟨z,?_,⟨(same 0 (by decide) (by decide) (by decide) (by decide)).trans base.1,
    (same 1 (by decide) (by decide) (by decide) (by decide)).trans base.2.1,
    (same 9 (by decide) (by decide) (by decide) (by decide)).trans base.2.2⟩,
    fun j hj h => same j (by omega) (by omega) (by omega) h,z42,spent,frame,?_⟩
  · rw [show 280*n+13 = 5 + ((7*(40*n)+7)+1) by omega]
    exact .seq setup (.seq loop reset)
  · intro i j
    rw [Nat.add_assoc]
    change y.mem (a+(i.val*n+j.val)) = (tape (7*(i.val*n+j.val)+8)).val
    rw [inside _ (primeFillIndex_lt i j),dropTape,
      show 5+(7*(i.val*n+j.val)+3) = 7*(i.val*n+j.val)+8 by omega]

end XYSort.RAM.WT
end

-- Solutions.PrefixHash
section
namespace XYSort.PrefixHash
open Finset Filter
variable {D M n : ℕ} {P : Finset ℕ}
/-- Failure simultaneously over all pairs, without fixing a query order. -/
def collisions {ι : Type} [Fintype ι] (P : Finset ℕ) (f : ι → ℕ) : Finset (Tape P) :=
  univ.filter fun x => ∃ i j, f i ≠ f j ∧ key x (f i) = key x (f j)

theorem no_collision {ι : Type} [Fintype ι] {f : ι → ℕ} {x : Tape P}
    (hx : x ∉ collisions P f) (i j : ι) :
    key x (f i) = key x (f j) ↔ f i = f j := by
  refine ⟨fun he => by_contra fun h => hx (mem_filter.mpr ⟨mem_univ _,i,j,h,he⟩),congrArg _⟩

/-- Distinct prime factors of a nonzero D-bit number contribute at least
a factor of two each. -/
theorem prime_factor_count {v : ℕ} (hv : 0 < v) (hd : v < 2^D) :
    v.primeFactors.card ≤ D := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ = ∏ _ ∈ v.primeFactors, 2 := (prod_const _).symm
    _ ≤ ∏ p ∈ v.primeFactors, p :=
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ v := Nat.le_of_dvd hv (Nat.prod_primeFactors_dvd v)
    _ ≤ _ := hd.le

theorem colliding_primes {a b : ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (ha : a < 2^D) (hb : b < 2^D) (hne : a ≠ b) :
    ((univ : Finset P).filter fun p => a % p.val = b % p.val).card ≤ D := by
  have bound (u v : ℕ) (hlt : u < v) (hv : v < 2^D) :
      ((univ : Finset P).filter fun p => u % p.val = v % p.val).card ≤ D := by
    have hd := Nat.sub_pos_of_lt hlt
    refine le_trans ?_ (prime_factor_count hd ((Nat.sub_le v u).trans_lt hv))
    apply card_le_card_of_injOn Subtype.val
    · intro p h
      exact Nat.mem_primeFactors.mpr
        ⟨hp _ p.property,(Nat.modEq_iff_dvd' hlt.le).mp (mem_filter.mp h).2,hd.ne'⟩
    · exact fun _ _ _ _ h => Subtype.ext h
  rcases lt_or_gt_of_ne hne with h | h
  · exact bound a b h hb
  · simpa only [eq_comm] using bound b a h ha

/-- A union bound over all ordered pairs of keys. -/
theorem collision_count {ι : Type} [Fintype ι] (f : ι → ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hf : ∀ i, f i < 2^D) :
    (collisions P f).card ≤ (Fintype.card ι)^2 * D^40 := by
  classical
  let bad := fun i j => univ.filter fun x : Tape P => f i ≠ f j ∧ key x (f i) = key x (f j)
  have one (i j) : (bad i j).card ≤ D^40 := by
    by_cases he : f i = f j
    · simp [bad,he]
    let S := (univ : Finset P).filter fun p => f i % p.val = f j % p.val
    have sub : bad i j ⊆ Fintype.piFinset (fun _ : Fin 40 => S) := by
      intro x hx
      exact Fintype.mem_piFinset.mpr fun k =>
        mem_filter.mpr ⟨mem_univ _,congrFun (mem_filter.mp hx).2.2 k⟩
    apply (card_le_card sub).trans
    rw [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]
    exact Nat.pow_le_pow_left (colliding_primes hp (hf i) (hf j) he) _
  have sub : collisions P f ⊆ univ.biUnion (fun i => univ.biUnion (bad i)) := by
    intro x hx
    obtain ⟨hu,i,j,hne,he⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr
      ⟨j,mem_univ _,mem_filter.mpr ⟨hu,hne,he⟩⟩⟩
  calc
    _ ≤ ∑ i, ∑ j, (bad i j).card := (card_le_card sub).trans
      (card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le))
    _ ≤ ∑ _ : ι, ∑ _ : ι, D^40 := sum_le_sum fun i _ => sum_le_sum fun j _ => one i j
    _ = _ := by simp [pow_two,Nat.mul_assoc]

/-- The full prime power dividing the central binomial coefficient is at
most 2m for each prime. The coefficient itself is at least 2^m. -/
private theorem central_count {m L : ℕ} (hm : 4 ≤ m) (hL : 2*m ≤ 2^L) :
    m ≤ L * (Nat.centralBinom m).primeFactors.card := by
  have hm' : 0 < 2*m := by omega
  have low : 2^m ≤ Nat.centralBinom m := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^m)
    calc
      2^m * 2^m = 4^m := by rw [← mul_pow]; rfl
      _ ≤ m * Nat.centralBinom m := (Nat.four_pow_lt_mul_centralBinom m hm).le
      _ ≤ _ := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ ≤ _ := low
    _ = ∏ p ∈ (Nat.centralBinom m).primeFactors, p ^ (Nat.centralBinom m).factorization p :=
      Nat.prod_primeFactors_pow_factorization (Nat.centralBinom_ne_zero m)
    _ ≤ ∏ _ ∈ (Nat.centralBinom m).primeFactors, 2^L := by
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p _
      rw [Nat.centralBinom_eq_two_mul_choose]
      exact (Nat.pow_factorization_choose_le hm').trans hL
    _ = _ := by rw [prod_const,pow_mul]

/-- A concrete interval lower bound, obtained from the central binomial
coefficient without a prime number theorem. Primes below n account for at
most n of its distinct factors. -/
theorem prime_list_lower (hn : 8 ≤ n) (hlarge : 144 * (ell n)^2 ≤ n) :
    n^3 ≤ (12 * ell n * (primes n).card)^2 := by
  let u := Nat.sqrt (n^3)
  let m := u / 2
  have hn0 : 0 < n := by omega
  have hu : n ≤ u := Nat.le_sqrt.mpr
    (by rw [← sq]; exact Nat.pow_le_pow_right hn0 (by decide))
  have hm : 4 ≤ m := by unfold m; omega
  have hmu : 2*m ≤ u := Nat.mul_div_le _ _
  have htop : u ≤ n^2 := by
    apply (Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)).mp
    rw [sq u,pow_two (n^2),← pow_add]
    exact (Nat.sqrt_le _).trans (Nat.pow_le_pow_right hn0 (by decide))
  have hell : n ≤ 2^ell n := (show n ≤ 2*n by omega).trans (Nat.le_pow_clog (by decide) _)
  have hcnt : m ≤ 2*ell n * (Nat.centralBinom m).primeFactors.card := by
    apply central_count hm
    rw [Nat.mul_comm 2 (ell n),pow_mul]
    exact (hmu.trans htop).trans (Nat.pow_le_pow_left hell 2)
  have sub : (Nat.centralBinom m).primeFactors ⊆ range n ∪ primes n := by
    intro p hp
    by_cases h : p < n
    · exact mem_union_left _ (mem_range.mpr h)
    obtain ⟨pp,pd,hz⟩ := Nat.mem_primeFactors.mp hp
    have hle : p ≤ 2*m := by
      by_contra! hlt
      have pos := pp.factorization_pos_of_dvd hz pd
      rw [Nat.centralBinom_eq_two_mul_choose,Nat.factorization_choose_eq_zero_of_lt hlt] at pos
      omega
    exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨le_of_not_gt h,hle.trans hmu⟩,pp⟩)
  have hc := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at hc
  have bound : m ≤ 2*ell n*(n+(primes n).card) := hcnt.trans (Nat.mul_le_mul_left _ hc)
  have absorb : 12*ell n*n ≤ u := by
    apply Nat.le_sqrt.mpr
    calc
      _ = 144*(ell n)^2*n^2 := by ring
      _ ≤ n*n^2 := Nat.mul_le_mul_right _ hlarge
      _ = _ := by ring
  have hs : u+1 ≤ 3*m := by unfold m at *; omega
  have enough : u+1 ≤ 12 * ell n * (primes n).card := by
    linarith only [hs,absorb,bound]
  exact (Nat.lt_succ_sqrt' _).le.trans (Nat.pow_le_pow_left enough _)

theorem eventually_prime_list_lower :
    ∀ᶠ n : ℕ in atTop, n^3 ≤ (12 * ell n * (primes n).card)^2 := by
  filter_upwards [eventually_ge_atTop 8,eventually_polylog 144 2 (by decide)] with n hn he
  exact prime_list_lower hn he

private theorem collision_numeric {C L : ℕ} (hn : 0 < n) (he : 0 < ell n)
    (hD : D ≤ C*n*ell n) (hM : M ≤ n^4)
    (hp : n^3 ≤ (12 * ell n * L)^2) (hl : (12*C)^40 * (ell n)^80 ≤ n) :
    M^2 * D^40 * n^8 ≤ L^40 := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (12 * ell n)^40)
  calc
    _ ≤ (12 * ell n)^40 * ((n^4)^2 * (C*n*ell n)^40 * n^8) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.pow_le_pow_left hM _) (Nat.pow_le_pow_left hD _)))
    _ = ((12*C)^40 * (ell n)^80) * n^56 := by ring
    _ ≤ n * n^56 := Nat.mul_le_mul_right _ hl
    _ = n^57 := by ring
    _ ≤ n^60 := Nat.pow_le_pow_right hn (by decide)
    _ = (n^3)^20 := by ring
    _ ≤ ((12 * ell n * L)^2)^20 := Nat.pow_le_pow_left hp _
    _ = _ := by ring

/-- The fixed family may contain every prefix of all n² values in both
representations. These bounds hold uniformly in the values of the entries. -/
theorem eventually_collision_bound (C : ℕ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ {D : ℕ} {ι : Type} [Fintype ι] (f : ι → ℕ),
      D ≤ C*n*ell n → Fintype.card ι ≤ 2*n^2*(D+1) → (∀ i, f i < 2^D) →
      ((collisions (primes n) f).card : ℝ) / Fintype.card (Tape (primes n)) ≤
        1 / (n:ℝ)^8 := by
  filter_upwards [eventually_ge_atTop 8,eventually_prime_list_lower,
    eventually_polylog (2*(C+1)) 1 (by positivity),
    eventually_polylog ((12*C)^40) 80 (by positivity)] with n hn hp he hl
  intro D ι inst f hD hM hf
  have hn' : 0 < n := by omega
  have he' : 0 < ell n := Nat.clog_pos (by decide) (by omega)
  have hcard : 0 < (primes n).card := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at hp
    exact (by positivity : 0 < n^3).not_ge hp
  have hδ : D+1 ≤ (C+1)*n*ell n := by
    have h1 : 1 ≤ n*ell n := Nat.mul_pos hn' he'
    rw [Nat.add_mul,one_mul,Nat.add_mul]
    exact Nat.add_le_add hD h1
  rw [pow_one] at he
  have hm : Fintype.card ι ≤ n^4 := by
    calc
      _ ≤ _ := hM
      _ ≤ 2*n^2*((C+1)*n*ell n) := Nat.mul_le_mul_left _ hδ
      _ = 2*(C+1)*ell n * n^3 := by ring
      _ ≤ n*n^3 := Nat.mul_le_mul_right _ he
      _ = _ := by ring
  have hc := Nat.mul_le_mul_right (n^8) (collision_count f (primes_prime (n := n)) hf)
  have h := hc.trans (collision_numeric hn' he' hD hm hp hl)
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul]
  exact_mod_cast h

theorem eventually_primes_nonempty : ∀ᶠ n : ℕ in atTop, (primes n).Nonempty := by
  filter_upwards [eventually_prime_list_lower,eventually_ge_atTop 1] with n hp hn
  by_contra h
  rw [not_nonempty_iff_eq_empty.mp h,card_empty,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at hp
  exact (Nat.pow_pos (show 0 < n by omega)).not_ge hp

/-- Section 6.2. Once the n² integers are fixed, a single tape tests every
same-length prefix pair in both representations, hence also any adaptive
sequence of such tests, outside a set of probability at most n⁻⁸. -/
theorem eventually_prefixes (C : ℕ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ {d : ℕ} (v : Fin n × Fin n → ℕ),
      d+3 ≤ C*n*ell n → (∀ p, v p < 2^d) →
      ∃ bad : Finset (Tape (primes n)),
        (bad.card : ℝ) / Fintype.card (Tape (primes n)) ≤ 1 / (n:ℝ)^8 ∧
        ∀ x ∉ bad, ∀ (shift : Bool) (t : ℕ), t ≤ d+3 → ∀ p q,
          key x (representedPrefix (d+3) shift t (v p)) =
            key x (representedPrefix (d+3) shift t (v q)) ↔
          representedPrefix (d+3) shift t (v p) =
            representedPrefix (d+3) shift t (v q) := by
  filter_upwards [eventually_collision_bound C hC] with n h
  intro d v hD hv
  let I := Bool × (Fin n × Fin n) × Fin (d+3+1)
  let f := fun i : I => representedPrefix (d+3) i.1 i.2.2.val (v i.2.1)
  have hM : Fintype.card I ≤ 2*n^2*(d+3+1) := by
    simp [I,Fintype.card_prod,pow_two,mul_assoc]
  have hf (i : I) : f i < 2^(d+3) := by
    unfold f representedPrefix prefixBits
    refine (Nat.div_le_self _ _).trans_lt ?_
    split
    · exact shifted_fits (hv _)
    · exact (hv _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨collisions (primes n) f,h f hD hM hf,?_⟩
  intro x hx shift t ht p q
  exact no_collision hx (shift,p,⟨t,Nat.lt_succ_of_le ht⟩) (shift,q,⟨t,Nat.lt_succ_of_le ht⟩)

end XYSort.PrefixHash
end

-- Solutions.TrieHash
section
namespace XYSort.Trie
open Finset PrefixHash
variable {D d n : ℕ} {P : Finset ℕ}
private theorem read_answers {T : Finset Record} {k : ℕ × ℕ}
    {U : Finset ShortRecord} {h : ℕ × (Fin 40 → ℕ)}
    (eq : ∀ r, (h,r) ∈ U ↔ (k,r) ∈ T) :
    (let R := U.filter fun e => e.1 = h
     if b : R.Nonempty then some ((R.image Prod.snd).min' (b.image _)) else none) = read T k := by
  let L := U.filter fun e => e.1 = h
  let R := T.filter fun e => e.1 = k
  have same : L.image Prod.snd = R.image Prod.snd := by
    ext r
    simp [L,R,eq]
  have iff : L.Nonempty ↔ R.Nonempty := by
    rw [← image_nonempty (f := Prod.snd),same,image_nonempty]
  by_cases b : L.Nonempty
  · have c := iff.mp b
    rw [read]
    dsimp only
    rw [dif_pos b,dif_pos c]
    congr 1
    have aux {A B : Finset ℕ} (e : A = B) (ha : A.Nonempty) (hb : B.Nonempty) : A.min' ha = B.min' hb := by
      subst B; rfl
    exact aux same _ _
  · have c := mt iff.mpr b
    rw [read]
    dsimp only
    rw [dif_neg b,dif_neg c]

theorem hashedAsk_eq {S : Finset ℕ} {x : ℕ} (w : Tape P)
    (exactKey : ∀ t ≤ D, ∀ y ∈ S,
      PrefixHash.key w (prefixBits D t y) = PrefixHash.key w (prefixBits D t x) →
      prefixBits D t y = prefixBits D t x) :
    hashedAsk w S D x = ask S D x := by
  funext t
  apply read_answers
  intro r
  constructor
  · intro h
    obtain ⟨⟨⟨a,k⟩,b⟩,mem,e⟩ := mem_image.mp h
    simp only [shorten,Prod.mk.injEq] at e
    obtain ⟨⟨rfl,key⟩,rfl⟩ := e
    obtain ⟨y,hy,hr,rfl,hs⟩ := mem_dictionary.mp mem
    have ht := (edge_least hs).1.trans (node_bound hr)
    exact mem_dictionary.mpr ⟨y,hy,hr,(exactKey _ ht y hy key).symm,hs⟩
  · intro h
    exact mem_image.mpr ⟨_,h,rfl⟩

theorem hashed_search {v : Cell n → ℕ} (w : Tape P)
    (exactKey : ∀ (shift : Bool) (t : ℕ), t ≤ D → ∀ p q,
          PrefixHash.key w (representedPrefix D shift t (v p)) =
            PrefixHash.key w (representedPrefix D shift t (v q)) ↔
          representedPrefix D shift t (v p) = representedPrefix D shift t (v q))
    (b : Bool) (S : Finset (Cell n)) (p : Cell n) (H : Finset ℕ) :
    let f := reprValues v D b
    search (hashedAsk w (S.image f) D (f p)) (candidates D (depths D H)) =
      seek (S.image f) D (f p) H := by
  intro f
  rw [hashedAsk_eq w ?_]
  · rfl
  intro t ht y hy
  obtain ⟨q,_,rfl⟩ := mem_image.mp hy
  have ok := (exactKey b t ht q p).mp
  unfold f reprValues
  cases b <;> exact ok

end XYSort.Trie
end

-- Solutions.TrieBudget
section
namespace XYSort.Trie
variable {n : ℕ}
/-- The padded depth tree for the integer model has logarithmic height. -/
theorem model_height (hn : 2 ≤ n) :
    height (modelBits n + 3) + 1 ≤ 4 * ell n := by
  have he := (parameter_bounds hn).1
  have ht : 2*n ≤ 2^(ell n) := Nat.le_pow_clog (by decide) _
  let c := if 120000000 ≤ n then 120000000 else 2
  have hc : 2 ≤ c ∧ c ≤ n := by unfold c; split <;> omega
  have hn' : n ≤ 2^(ell n) := by omega
  have hu : c*n*ell n ≤ 2^(ell n) * 2^(ell n) * 2^(ell n) :=
    Nat.mul_le_mul (Nat.mul_le_mul (hc.2.trans hn') hn') Nat.lt_two_pow_self.le
  have hl := Nat.mul_le_mul (Nat.mul_le_mul hc.1 hn) he
  have bound : height (modelBits n + 3) ≤ ell n + ell n + ell n + 1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ,pow_add,pow_add]
    change c*n*ell n+2+3+1 ≤ _
    omega
  omega

theorem model_candidate_bound (hn : 2 ≤ n) (H : Finset ℕ) (hH : H.card ≤ 72*(Lpar n)^22) :
    let D := modelBits n + 3
    (candidates D (depths D H)).card ≤ 2^10 * (ell n)^45 := by
  intro D
  apply (scale_candidates_card D H).trans
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hH) (model_height hn)).trans
  calc
    _ = 864 * (ell n)^45 := by unfold Lpar; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

private theorem ell_le_double_log (n : ℕ) :
    ell n ≤ 2^(Nat.log 2 (Nat.log 2 n)+2) := by
  let m := Nat.log 2 n
  let k := Nat.log 2 m
  have h₁ : ell n ≤ m+2 := by
    apply Nat.clog_le_of_le_pow
    have : n < 2^(m+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [show m+2 = m+1+1 from rfl,pow_succ]
    omega
  have h₂ : m < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  change ell n ≤ 2^(k+2)
  rw [show k+2 = k+1+1 from rfl,pow_succ]
  omega

/-- Two dictionary lookups per search round give O(log log n) lookups
for each retained list, including the case of an empty list. -/
theorem lookup_budget (hn : 2 ≤ n) (H : Finset ℕ) (hH : H.card ≤ 72*(Lpar n)^22) :
    let D := modelBits n + 3
    2 * (2 * Nat.clog 2 (candidates D (depths D H)).card + 1) ≤
      402 * (Nat.log 2 (Nat.log 2 n) + 1) := by
  intro D
  have bound : Nat.clog 2 (candidates D (depths D H)).card ≤
      10 + (Nat.log 2 (Nat.log 2 n)+2)*45 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add,pow_mul]
    exact (model_candidate_bound hn H hH).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (ell_le_double_log n) 45))
  omega

end XYSort.Trie
end

-- Solutions.TrieSpace
section
namespace XYSort.Trie
open Finset
variable {S : Finset ℕ} {D y z r : ℕ}
/-- A common node determines all records on its incoming edge. -/
theorem edgeRecords_common (small : ∀ y ∈ S, y < 2^D) (hy : y ∈ S) (hz : z ∈ S)
    (hr : r ≤ D) (eq : prefixBits D r y = prefixBits D r z) :
    edgeRecords S D y r = edgeRecords S D z r := by
  have same := low_common small hy hz (le_lcp hr eq)
  ext ⟨⟨t,k⟩,b⟩
  rw [edge_mem,edge_mem,same]
  by_cases start : Starts (edge (low (nodes S D z) r) r) t
  · rw [prefixBits_shorten (edge_least start).1 hr eq]
  · simp [start]

/-- Choose one leaf per node to generate exactly the stored dictionary.
The root is treated as an edge of depth zero. -/
theorem dictionary_by_nodes (S : Finset ℕ) (D : ℕ) (small : ∀ y ∈ S, y < 2^D) :
    ∃ rep : ℕ × ℕ → ℕ,
      (∀ k ∈ nodeKeys S D, rep k ∈ S ∧ k.1 ∈ nodes S D (rep k) ∧
        k.2 = prefixBits D k.1 (rep k)) ∧
      dictionary S D = (nodeKeys S D).biUnion fun k => edgeRecords S D (rep k) k.1 := by
  have witness : ∀ k ∈ nodeKeys S D, ∃ z ∈ S,
      k.1 ∈ nodes S D z ∧ k.2 = prefixBits D k.1 z := by
    intro k hk
    obtain ⟨z,hz,hm⟩ := mem_biUnion.mp hk
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hm
    exact ⟨z,hz,hs,rfl⟩
  let rep := fun k => if h : k ∈ nodeKeys S D then Classical.choose (witness k h) else 0
  have spec : ∀ k ∈ nodeKeys S D, rep k ∈ S ∧ k.1 ∈ nodes S D (rep k) ∧
      k.2 = prefixBits D k.1 (rep k) := by
    intro k hk
    simpa only [rep,dif_pos hk] using Classical.choose_spec (witness k hk)
  refine ⟨rep,spec,Subset.antisymm ?_ ?_⟩
  · intro record h
    obtain ⟨y,hy,he⟩ := mem_biUnion.mp h
    obtain ⟨r,hr,hm⟩ := mem_biUnion.mp he
    have hk := nodeKey_mem hy hr
    obtain ⟨hz,_,eq⟩ := spec _ hk
    refine mem_biUnion.mpr ⟨_,hk,?_⟩
    rwa [edgeRecords_common small hy hz (node_bound hr) eq] at hm
  · intro record h
    obtain ⟨k,hk,he⟩ := mem_biUnion.mp h
    obtain ⟨hz,hr,_⟩ := spec k hk
    exact mem_biUnion.mpr ⟨_,hz,mem_biUnion.mpr ⟨_,hr,he⟩⟩

/-- Two dyadic pieces per height per compressed-trie node suffice. -/
theorem dictionary_card (S : Finset ℕ) (D : ℕ) (small : ∀ y ∈ S, y < 2^D) :
    (dictionary S D).card ≤ (2*S.card+1)*(2*(height D+1)) := by
  obtain ⟨rep,spec,eq⟩ := dictionary_by_nodes S D small
  rw [eq]
  refine le_trans ?_ (Nat.mul_le_mul_right _ (nodeKeys_card S D small))
  apply card_biUnion_le_card_mul
  intro k hk
  have le := node_bound (spec k hk).2.1
  exact card_image_le.trans ((edge_card _ _).trans (Nat.mul_le_mul_left _
    (Nat.succ_le_succ (Nat.clog_mono_right 2 (Nat.succ_le_succ le)))))

end XYSort.Trie
end

-- Solutions.TrieCosts
section
namespace XYSort.Trie
open Finset
variable {n d : ℕ} [NeZero d]
theorem probe_bound (hn : 2 ≤ n) (S : Finset (Cell n)) (v : Cell n → ℕ)
    (bound : ∀ p, v p < 2^(modelBits n+3)) (p : Cell n)
    (H : Finset ℕ) (hH : H.card ≤ 72*(Lpar n)^22) :
    probes S v p H ≤ 402 * (Nat.log 2 (Nat.log 2 n) + 1) := by
  have small : ∀ y ∈ S.image v, y < 2^(modelBits n+3) := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact bound i
  exact (seek_cost small (bound p) H).trans (lookup_budget hn H hH)

theorem value_costs (hn : 2 ≤ n) (u : Cell n → Fin d) (a : Cell n → ℕ)
    (A B : Fin n → ℤ) (small : ∀ p, intVals A B p < 2^(modelBits n))
    (guarantee : GuessGuarantee u a A B (Lpar n) (modelBits n)) :
    ValueCosts u a A B := by
  unfold ValueCosts
  intro v w S R
  have hv (p) : v p < 2^(modelBits n+3) :=
    (small p).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hw (p) : w p < 2^(modelBits n+3) := shifted_fits (small p)
  constructor
  · have bound (f : Cell n → ℕ) (hf : ∀ p, f p < 2^(modelBits n+3)) :
        (dictionary (S.image f) (modelBits n+3)).card ≤ (2*S.card+1)*(8*ell n) := by
      apply (dictionary_card _ _ ?_).trans
      · have h := model_height hn
        exact Nat.mul_le_mul (Nat.succ_le_succ (Nat.mul_le_mul_left _ card_image_le)) (by omega)
      · intro y hy
        obtain ⟨p,_,rfl⟩ := mem_image.mp hy
        exact hf p
    exact (Nat.add_le_add (bound v hv) (bound w hw)).trans_eq (by ring)
  · have single (p : Cell n) :
        probeCost S v R (Lpar n) p ≤ 1608 * (Nat.log 2 (Nat.log 2 n)+1) := by
      let row := rowScales R ((Lpar n)^10) p.1
      let col := columnScales R ((Lpar n)^10) p.2
      have r := (guarantee.1 p.1).1
      have c := (guarantee.1 p.2).2
      have h1 := probe_bound hn S v hv p row r
      have h2 := probe_bound hn S w hw p row r
      have h3 := probe_bound hn S v hv p col c
      have h4 := probe_bound hn S w hw p col c
      change probes S v p row + probes S w p row + probes S v p col + probes S w p col ≤ _
      omega
    apply (sum_le_sum (s := univ) (fun p _ => single p)).trans
    simp only [sum_const,card_univ,smul_eq_mul,Cell,Fintype.card_prod,Fintype.card_fin,budget]
    exact le_of_eq (by ring)

end XYSort.Trie
end

-- Solutions.ProductModulus
section
namespace XYSort
open Finset Filter
variable {D d n q : ℕ}
namespace PrefixHash
variable {P : Finset ℕ}
def modulus (w : Tape P) : ℕ := ∏ i, (w i).val

theorem modulus_pos (w : Tape (primes n)) : 0 < modulus w :=
  prod_pos fun i _ => (primes_prime _ (w i).property).pos

theorem modulus_le (w : Tape (primes n)) : modulus w ≤ n^60 := by
  apply (Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)).mp
  unfold modulus
  rw [← prod_pow]
  calc
    _ ≤ ∏ _ : Fin 40, n^3 := by
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro i _
      rw [sq]
      exact Nat.le_sqrt.mp (mem_Icc.mp (mem_filter.mp (w i).property).1).2
    _ = (n^60)^2 := by rw [prod_const,card_univ,Fintype.card_fin,← pow_mul,← pow_mul]

/-- Each coordinate can be recovered even when the factors are not coprime. -/
theorem key_modulus (w : Tape P) (a : ℕ) : key w (a % modulus w) = key w a := by
  funext i
  exact Nat.mod_mod_of_dvd _ (dvd_prod_of_mem (fun j => (w j).val) (mem_univ i))

theorem exact_modulus {v : Cell n → ℕ} (w : Tape P)
    (ok : ∀ (b : Bool) (t : ℕ), t ≤ D → ∀ p p',
      key w (representedPrefix D b t (v p)) = key w (representedPrefix D b t (v p')) ↔
      representedPrefix D b t (v p) = representedPrefix D b t (v p')) :
    ExactPrefixes v D (modulus w) := by
  intro b t ht p p'
  refine ⟨fun he => (ok b t ht p p').mp ?_,fun he => congrArg (· % modulus w) he⟩
  simpa only [key_modulus] using congrArg (key w) he

end PrefixHash
open PrefixHash
namespace Trie
def productAsk (q : ℕ) (S : Finset ℕ) (D x t : ℕ) : Option ℕ :=
  read ((dictionary S D).image (reduceRecord q)) (t,prefixBits D t x % q)

private theorem read_congr {T U : Finset Record} {k l : ℕ × ℕ}
    (eq : ∀ r, (k,r) ∈ T ↔ (l,r) ∈ U) : read T k = read U l := by
  let F := fun A : Finset ℕ => if h : A.Nonempty then some (A.min' h) else none
  have as_min (R : Finset Record) (a : ℕ × ℕ) :
      read R a = F ((R.filter fun e => e.1 = a).image Prod.snd) := by
    unfold read
    dsimp only [F]
    split
    next yes => rw [dif_pos (yes.image _)]
    next no => rw [dif_neg (mt image_nonempty.mp no)]
  rw [as_min,as_min]
  apply congrArg F
  ext r
  simp [eq]

theorem productAsk_eq {S : Finset ℕ} {x : ℕ}
    (ok : ∀ t ≤ D, ∀ y ∈ S, prefixBits D t y % q = prefixBits D t x % q →
      prefixBits D t y = prefixBits D t x) :
    productAsk q S D x = ask S D x := by
  funext t
  apply read_congr
  intro r
  constructor
  · intro h
    obtain ⟨⟨⟨a,k⟩,b⟩,mem,e⟩ := mem_image.mp h
    simp only [reduceRecord,Prod.mk.injEq] at e
    obtain ⟨⟨rfl,key⟩,rfl⟩ := e
    obtain ⟨y,hy,hr,rfl,hs⟩ := mem_dictionary.mp mem
    have ht := (edge_least hs).1.trans (node_bound hr)
    exact mem_dictionary.mpr ⟨y,hy,hr,(ok _ ht y hy key).symm,hs⟩
  · intro h
    exact mem_image.mpr ⟨_,h,rfl⟩

theorem product_search {v : Cell n → ℕ} (ok : ExactPrefixes v D q)
    (b : Bool) (S : Finset (Cell n)) (p : Cell n) (H : Finset ℕ) :
    let f := reprValues v D b
    search (productAsk q (S.image f) D (f p)) (candidates D (depths D H)) =
      seek (S.image f) D (f p) H := by
  intro f
  rw [productAsk_eq ?_]
  · rfl
  intro t ht y hy
  obtain ⟨p',_,rfl⟩ := mem_image.mp hy
  have he := (ok b t ht p' p).mp
  unfold f reprValues
  cases b <;> exact he

end Trie
/-- Apply the product modulus directly to the guarantee exported by the
model stage. One draw suffices for every dictionary and every search. -/
theorem ReliablePrefixes.product_modulus {v : Cell n → ℕ} (h : ReliablePrefixes v d) :
    (primes n).Nonempty ∧ ∃ bad : Finset (Tape (primes n)),
      (bad.card : ℝ) / Fintype.card (Tape (primes n)) ≤ 1 / (n:ℝ)^8 ∧
      ∀ w ∉ bad, 0 < modulus w ∧ modulus w ≤ n^60 ∧ ExactPrefixes v (d+3) (modulus w) ∧
        ∀ (b : Bool) (S : Finset (Cell n)) (p : Cell n) (H : Finset ℕ),
          let f := Trie.reprValues v (d+3) b
          Trie.search (Trie.productAsk (modulus w) (S.image f) (d+3) (f p))
            (Trie.candidates (d+3) (depths (d+3) H)) = Trie.seek (S.image f) (d+3) (f p) H := by
  obtain ⟨ne,bad,prob,ok⟩ := h
  refine ⟨ne,bad,prob,?_⟩
  intro w hw
  have e := exact_modulus w (ok w hw).1
  exact ⟨modulus_pos w,modulus_le w,e,Trie.product_search e⟩

end XYSort
end

-- Solutions.PrimeTest
section
namespace XYSort.RAM.WT
private def Tested (p d : ℕ) := ∀ j, 2 ≤ j → j < d → ¬ j ∣ p

private theorem tested_next (p d : ℕ) (hd : 2 ≤ d) :
    Tested p (d+1) ↔ Tested p d ∧ p % d ≠ 0 := by
  constructor
  · intro h
    exact ⟨fun j hj hlt => h j hj (by omega),fun h0 =>
      h d hd (by omega) (Nat.dvd_iff_mod_eq_zero.mpr h0)⟩
  · rintro ⟨h,hrem⟩ j hj hlt
    by_cases e : j = d
    · subst j
      exact fun hdiv => hrem (Nat.dvd_iff_mod_eq_zero.mp hdiv)
    · exact h j hj (by omega)

section
open scoped Classical
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
private theorem divisor_step (tape : ℕ → Fin (radix P n)) (s : Data) (p d : ℕ)
    (hd : 2 ≤ d) (hspace : (d+1)*(d+1) < radix P n)
    (base : MS.Base n s) (rp : s.reg 22 = p) (r3 : s.reg 3 = d)
    (h2 : s.reg 2 = if Tested p d then 1 else 0) :
    ∃ z, Exec P X Y tape divisorStep s 5 z ∧ z.mem = s.mem ∧ MS.Stable s z 21 ∧
      z.reg 3 = d+1 ∧ z.reg 4 = (d+1)*(d+1) ∧
      z.reg 2 = if Tested p (d+1) then 1 else 0 := by
  let r := calculate P X Y tape s divisorCalc
  have fit : d+1 < radix P n := (Nat.le_mul_of_pos_right _ (by omega)).trans_lt hspace
  have fit' : p%d < radix P n := (Nat.mod_lt _ (show 0<d by omega)).trans (by omega)
  have r5 : r.reg 5 = p%d := by
    simp [r,divisorCalc,calculate,Prim.eval,Data.write,Op.eval,rp,r3,Nat.mod_eq_of_lt fit']
  have r9 : r.reg 9 = 0 := base.2.2
  have r3' : r.reg 3 = d+1 := by
    simp [r,divisorCalc,calculate,Prim.eval,Data.write,Op.eval,base.2.1,r3,Nat.mod_eq_of_lt fit]
  have r4' : r.reg 4 = (d+1)*(d+1) := by
    simp [r,divisorCalc,calculate,Prim.eval,Data.write,Op.eval,base.2.1,r3,
      Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt hspace]
  have st : MS.Stable s r 21 := by
    intro j hj
    simp [r,divisorCalc,calculate,Prim.eval,Data.write,show j ≠ 3 by omega,
      show j ≠ 4 by omega,show j ≠ 5 by omega]
  by_cases h : p%d = 0
  · have no : ¬ Tested p (d+1) := fun hh => ((tested_next p d hd).mp hh).2 h
    refine ⟨_,.seq (straight_exec P X Y divisorCalc tape s) (.ifTrue
      (show r.reg 5 ≤ r.reg 9 by omega) (.prim (.const 2 0))),rfl,?_,r3',r4',?_⟩
    · intro j hj
      exact Eq.trans (show _ = r.reg j by
        simp only [Prim.eval,Data.write,show j ≠ 2 by omega,if_false]
        rfl) (st j hj)
    · simp [Prim.eval,Data.write,no]
  · have eq : Tested p (d+1) ↔ Tested p d := by rw [tested_next p d hd,and_iff_left h]
    refine ⟨r,.seq (straight_exec P X Y divisorCalc tape s) (.ifFalse
      (show ¬ r.reg 5 ≤ r.reg 9 by omega) .skip),rfl,st,r3',r4',?_⟩
    rw [if_congr eq rfl rfl]
    exact h2

private theorem divisor_loop (tape : ℕ → Fin (radix P n)) (s : Data) (p d k : ℕ)
    (hn : 2 ≤ n) (space : n^3+2 < radix P n) (hp : p < n^2) (hp2 : 2 ≤ p)
    (hd : 2 ≤ d) (len : d+k = p.sqrt+1)
    (base : MS.Base n s) (rp : s.reg 22 = p) (r3 : s.reg 3 = d) (r4 : s.reg 4 = d*d)
    (h2 : s.reg 2 = if Tested p d then 1 else 0) :
    ∃ z, Exec P X Y tape divisorLoop s (7*k+2) z ∧ z.mem = s.mem ∧ MS.Stable s z 21 ∧
      z.reg 2 = if p.Prime then 1 else 0 := by
  induction k generalizing d s tape with
  | zero =>
    have gt : p < d*d := Nat.sqrt_lt.mp (by omega)
    have eq : Tested p d ↔ p.Prime := by
      rw [Nat.prime_def_le_sqrt,and_iff_right hp2]
      unfold Tested
      simp only [show d = p.sqrt+1 by omega,Nat.lt_succ_iff]
    refine ⟨s,.whileFalse (by omega),rfl,fun _ _ => rfl,?_⟩
    simpa only [eq] using h2
  | succ k ih =>
    have le : d*d ≤ p := Nat.le_sqrt.mp (by omega)
    have hs : p.sqrt < n := Nat.sqrt_lt.mpr (by rwa [← pow_two])
    have hdn : d+1 ≤ n := by omega
    have hspace : (d+1)*(d+1) < radix P n := by
      have grow : n^2 ≤ n^3 := Nat.pow_le_pow_right (by omega) (by decide)
      exact (Nat.mul_le_mul hdn hdn).trans_lt (by rw [← pow_two]; omega)
    obtain ⟨r,step,mem,st,r3',r4',h2'⟩ := divisor_step P X Y (dropTape tape 1) s p d
      hd hspace base rp r3 h2
    have base' : MS.Base n r := ⟨(st _ (by decide)).trans base.1,
      (st _ (by decide)).trans base.2.1,(st _ (by decide)).trans base.2.2⟩
    obtain ⟨z,loop,mem',st',hz⟩ := ih (dropTape tape 7) r (d+1) (by omega) (by omega)
      base' ((st _ (by decide)).trans rp) r3' r4' h2'
    refine ⟨z,?_,mem'.trans mem,fun j hj => (st' j hj).trans (st j hj),hz⟩
    rw [show 7*(k+1)+2 = 1+5+1+(7*k+2) by omega]
    exact .whileTrue (by omega) step loop

end
theorem prime_correct {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (p : ℕ) (hn : 2 ≤ n) (space : n^3+2 < radix P n) (hp : p < n^2)
    (base : MS.Base n s) (rp : s.reg 22 = p) :
    ∃ u ≤ 100*n, ∃ z, Exec P X Y tape primeCmd s u z ∧ z.mem = s.mem ∧ MS.Stable s z 21 ∧
      z.reg 2 = (if p ∈ PrefixHash.primes n then 1 else 0) := by
  have h0 := base.1
  have mem : p ∈ PrefixHash.primes n ↔ (n ≤ p ∧ p ≤ (n^3).sqrt) ∧ p.Prime := by
    rw [PrefixHash.primes,Finset.mem_filter,Finset.mem_Icc]
  by_cases lower : n ≤ p
  · have hp2 : 2 ≤ p := hn.trans lower
    have hpos : 0 < p := by omega
    have sq : 4 ≤ n^2 := Nat.pow_le_pow_left hn 2
    have grow : n^2 ≤ n^3 := Nat.pow_le_pow_right (by omega) (by decide)
    have fit1 : 1 < radix P n := by omega
    have fit2 : 2 < radix P n := by omega
    have fit4 : 4 < radix P n := by omega
    have fitSq : n*n < radix P n := by rw [← pow_two]; omega
    have cube : n*n*n = n^3 := by rw [pow_succ, pow_two]
    have fitCube : n^3 < radix P n := by omega
    have fitDiv := (Nat.div_le_self (n^3) p).trans_lt fitCube
    let t := dropTape tape 1
    let r := calculate P X Y t s primeInit
    have r5 : r.reg 5 = n^3/p := by
      simp [r,primeInit,calculate,Prim.eval,Data.write,Op.eval,h0,rp,Nat.mod_eq_of_lt fitSq,
        cube,Nat.mod_eq_of_lt fitCube,Nat.mod_eq_of_lt fitDiv]
    have st : MS.Stable s r 21 := by
      intro j hj
      simp [r,primeInit,calculate,Prim.eval,Data.write,show j ≠ 2 by omega,
        show j ≠ 3 by omega,show j ≠ 4 by omega,show j ≠ 5 by omega]
    have rp' : r.reg 22 = p := rp
    have bound : p ≤ (n^3).sqrt ↔ p ≤ n^3/p := by
      rw [Nat.le_sqrt,Nat.le_div_iff_mul_le hpos]
    by_cases upper : p ≤ (n^3).sqrt
    · have guard : r.reg 22 ≤ r.reg 5 := by rw [rp',r5]; exact bound.mp upper
      have init : Tested p 2 := by intro j hj hlt; omega
      have r2 : r.reg 2 = 1 := by
        simp [r,primeInit,calculate,Prim.eval,Data.write,Nat.mod_eq_of_lt fit1]
      have r3 : r.reg 3 = 2 := by
        simp [r,primeInit,calculate,Prim.eval,Data.write,Nat.mod_eq_of_lt fit2]
      have r4 : r.reg 4 = 2*2 := by
        simp [r,primeInit,calculate,Prim.eval,Data.write,Nat.mod_eq_of_lt fit4]
      have base' : MS.Base n r := ⟨base.1,base.2.1,base.2.2⟩
      have hs : p.sqrt < n := Nat.sqrt_lt.mpr (by rwa [← pow_two])
      have hmin : 1 ≤ p.sqrt := Nat.le_sqrt.mpr (by omega)
      obtain ⟨z,loop,mem',st',hz⟩ := divisor_loop P X Y (dropTape (dropTape t 6) 1)
        r p 2 (p.sqrt-1) hn space hp hp2 le_rfl (by omega) base' rp' r3 r4 (by rwa [if_pos init])
      refine ⟨1+(6+(1+(7*(p.sqrt-1)+2))),by omega,z,.ifTrue (by omega)
        (.seq (straight_exec P X Y primeInit t s) (.ifTrue guard loop)),mem',
        fun j hj => (st' j hj).trans (st j hj),?_⟩
      simpa only [mem,lower,upper,true_and] using hz
    · have guard : ¬ r.reg 22 ≤ r.reg 5 := by rw [rp',r5,← bound]; exact upper
      have bad : p ∉ PrefixHash.primes n := fun h => upper (mem.mp h).1.2
      refine ⟨1+(6+(1+1+1)),by omega,_,.ifTrue (by omega)
        (.seq (straight_exec P X Y primeInit t s) (.ifFalse guard (.prim (.const 2 0)))),rfl,?_,?_⟩
      · intro j hj
        simp [primeInit,calculate,Prim.eval,Data.write,show j ≠ 2 by omega,
          show j ≠ 3 by omega,show j ≠ 4 by omega,show j ≠ 5 by omega]
      · simp [Prim.eval,Data.write,bad]
  · have bad : p ∉ PrefixHash.primes n := fun h => lower (mem.mp h).1.1
    refine ⟨3,by omega,_,.ifFalse (by omega) (.prim (.const 2 0)),rfl,?_,?_⟩
    · intro j hj
      simp [Prim.eval,Data.write,show j ≠ 2 by omega]
    · simp [Prim.eval,Data.write,bad]

end XYSort.RAM.WT
end

-- Solutions.PrimeSelect
section
namespace XYSort.RAM.WT
open Finset MS
variable {n B : ℕ}
private def Selected (W : Fin n → Fin B) (i p : ℕ) : Prop :=
  (p = 1 ∧ ∀ j ∈ primeIndices W, i ≤ j.val) ∨
  ∃ k ∈ primeIndices W, k.val < i ∧ p = (W k).val % n^2 ∧
    ∀ j ∈ primeIndices W, j.val < i → j ≤ k

private theorem select_yes (W : Fin n → Fin B) (i : Fin n) (h : i ∈ primeIndices W) :
    Selected W (i.val+1) ((W i).val % n^2) :=
  .inr ⟨i,h,by omega,rfl,fun j _ hj => Fin.le_def.mpr (by omega)⟩

private theorem select_no {W : Fin n → Fin B} {i p : ℕ} (hi : i < n)
    (sel : Selected W i p) (h : (⟨i,hi⟩ : Fin n) ∉ primeIndices W) :
    Selected W (i+1) p := by
  have ne (j : Fin n) (hj : j ∈ primeIndices W) : j.val ≠ i := by
    intro he
    have eq : j = ⟨i,hi⟩ := Fin.ext he
    exact h (eq ▸ hj)
  rcases sel with ⟨eq,none⟩ | ⟨k,hk,lt,eq,max⟩
  · exact .inl ⟨eq,fun j hj => by have := ne j hj; have := none j hj; omega⟩
  · exact .inr ⟨k,hk,by omega,eq,fun j hj lt' => max j hj (by have := ne j hj; omega)⟩

private theorem select_done {W : Fin n → Fin B} {p : ℕ}
    (sel : Selected W n p) : p = primeChoice W := by
  unfold primeChoice
  split
  next h =>
    let k := (primeIndices W).max' h
    have hk : k ∈ primeIndices W := max'_mem _ h
    rcases sel with ⟨_,none⟩ | ⟨j,hj,_,eq,max⟩
    · exact (Nat.not_le.mpr k.isLt (none _ hk)).elim
    · have eq' : j = k := le_antisymm (le_max' _ _ hj) (max _ hk k.isLt)
      exact eq.trans (by rw [eq'])
  next h =>
    rcases sel with ⟨eq,_⟩ | ⟨j,hj,_⟩
    · exact eq
    · exact (h ⟨j,hj⟩).elim

theorem primeChoice_lt {W : Fin n → Fin B} (hn : 2 ≤ n) :
    primeChoice W < n^2 := by
  have sq : 2 ≤ n^2 := hn.trans (Nat.le_self_pow (by decide) n)
  unfold primeChoice
  split
  · exact Nat.mod_lt _ (by omega)
  · omega

private def SelectRegs (s : Data) (a n B : ℕ) : Prop :=
  Base n s ∧ s.reg 23 = a ∧ s.reg 27 = n^2 ∧ s.reg 28 = (B-1)/n^2*n^2

private theorem select_space (hn : 2 ≤ n) (space : n^3+2 < B) : n^2 < B := by
  have := Nat.pow_le_pow_right (show 0 < n by omega) (show 2 ≤ 3 by decide)
  omega

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
private theorem select_setup (a : ℕ) (hn : 2 ≤ n) (space : n^3+2 < radix P n)
    (base : Base n s) (ra : s.reg 23 = a) :
    ∃ d, Exec P X Y tape (straight selectSetup) s 7 d ∧ Stable s d 29 ∧ d.mem = s.mem ∧
      SelectRegs d a n (radix P n) ∧ d.reg 24 = 1 ∧ d.reg 25 = 0 ∧ d.reg 26 = 0+n-1 := by
  have sq := select_space hn space
  have ns := Nat.le_self_pow (show 2 ≠ 0 by decide) n
  have f1 : 1 < radix P n := by omega
  have f2 : (n+radix P n-1) % radix P n = n-1 := by
    rw [show n+radix P n-1 = radix P n+(n-1) by omega,Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
  have f3 : radix P n-1 < radix P n := by omega
  have f4 := (Nat.div_le_self (radix P n-1) (n^2)).trans_lt f3
  have f5 := (Nat.div_mul_le_self (radix P n-1) (n^2)).trans_lt f3
  refine ⟨_,straight_exec P X Y selectSetup tape s,?_,rfl,?_⟩
  · intro j hj
    simp only [selectSetup,calculate,Prim.eval,Data.write,show j ≠ 24 by omega,
      show j ≠ 25 by omega,show j ≠ 26 by omega,show j ≠ 27 by omega,show j ≠ 28 by omega,if_false]
  · simp (config := {decide := true}) only [selectSetup,calculate,Prim.eval,Data.write,
      Op.eval,SelectRegs,Base,if_false,if_true,base.1,base.2.1,base.2.2,ra,Nat.zero_add,
      Nat.zero_mod,← pow_two,Nat.mod_eq_of_lt f1,f2,Nat.mod_eq_of_lt sq,Nat.mod_eq_of_lt f3,
      Nat.mod_eq_of_lt f4,Nat.mod_eq_of_lt f5,and_self]

private theorem select_load (a i y : ℕ) (hn : 2 ≤ n) (space : n^3+2 < radix P n)
    (fit : a+i < radix P n) (word : y < radix P n)
    (regs : SelectRegs s a n (radix P n)) (idx : s.reg 25 = i) (read : s.mem (a+i) = y) :
    ∃ d, Exec P X Y tape (straight selectLoad) s 3 d ∧ d.mem = s.mem ∧
      (∀ j, j ≠ 22 → j ≠ 29 → d.reg j = s.reg j) ∧ d.reg 22 = y % n^2 ∧ d.reg 29 = y := by
  have sq := select_space hn space
  have mod := (Nat.mod_lt y (show 0 < n^2 by have := Nat.le_self_pow (show 2 ≠ 0 by decide) n; omega)).trans sq
  refine ⟨_,straight_exec P X Y selectLoad tape s,rfl,?_,?_⟩
  · intro j h22 h29
    simp only [selectLoad,calculate,Prim.eval,Data.write,h22,h29,if_false]
  · simp (config := {decide := true}) only [selectLoad,calculate,Prim.eval,Data.write,
      Op.eval,if_false,if_true,regs.2.1,regs.2.2.1,idx,read,Nat.mod_eq_of_lt fit,
      Nat.mod_eq_of_lt word,Nat.mod_eq_of_lt mod,and_self]

private theorem select_update (W : Fin n → Fin (radix P n)) (i : Fin n)
    (hn : 2 ≤ n) (space : n^3+2 < radix P n)
    (base : Base n s) (sel : Selected W i.val (s.reg 24))
    (cut : s.reg 28 = (radix P n-1)/n^2*n^2) (word : s.reg 29 = (W i).val)
    (rp : s.reg 22 = (W i).val % n^2)
    (flag : s.reg 2 = if (W i).val % n^2 ∈ PrefixHash.primes n then 1 else 0) :
    ∃ c ≤ 4, ∃ z, Exec P X Y tape selectUpdate s c z ∧ z.mem = s.mem ∧
      (∀ j, j ≠ 24 → z.reg j = s.reg j) ∧ Selected W (i.val+1) (z.reg 24) := by
  by_cases full : s.reg 28 ≤ s.reg 29
  · refine ⟨1+0,by decide,s,.ifTrue full .skip,rfl,fun _ _ => rfl,select_no i.isLt sel ?_⟩
    exact fun h => (Nat.not_lt_of_le (show (radix P n-1)/n^2*n^2 ≤ (W i).val by omega))
      (mem_filter.mp h).2.1
  by_cases prime : (W i).val % n^2 ∈ PrefixHash.primes n
  · rw [if_pos prime] at flag
    have yes : s.reg 1 ≤ s.reg 2 := by rw [flag,base.2.1]
    have ok : i ∈ primeIndices W := mem_filter.mpr ⟨mem_univ _,by omega,prime⟩
    refine ⟨1+(1+1)+1,by decide,_,.ifFalse full (.ifTrue yes (.prim (.bin 24 .add 22 9))),
      rfl,fun j hj => if_neg hj,?_⟩
    have small := (Nat.mod_lt (W i).val (show 0 < n^2 by
      have := Nat.le_self_pow (show 2 ≠ 0 by decide) n; omega)).trans (select_space hn space)
    change Selected W _ ((s.reg 22+s.reg 9) % radix P n)
    rw [base.2.2,Nat.add_zero (s.reg 22),rp,Nat.mod_eq_of_lt small]
    exact select_yes W i ok
  · rw [if_neg prime] at flag
    have no : ¬ s.reg 1 ≤ s.reg 2 := by rw [flag,base.2.1]; decide
    refine ⟨1+(1+0+1)+1,by decide,s,.ifFalse full (.ifFalse no .skip),rfl,
      fun _ _ => rfl,select_no i.isLt sel ?_⟩
    exact fun h => prime (mem_filter.mp h).2.2

private def SelectTest (test : Cmd) : Prop :=
  ∀ (v : Data) (u : ℕ → Fin (radix P n)) (p : ℕ), p < n^2 → Base n v → v.reg 22 = p →
    ∃ c ≤ 100*n, ∃ z, Exec P X Y u test v c z ∧ z.mem = v.mem ∧ Stable v z 21 ∧
      z.reg 2 = (if p ∈ PrefixHash.primes n then 1 else 0)

private def SelectInv (s : Data) (a : ℕ) (W : Fin n → Fin B) (i : ℕ) (v : Data) :=
  Stable s v 29 ∧ v.mem = s.mem ∧ SelectRegs v a n B ∧ Selected W i (v.reg 24)

private theorem select_step {test : Cmd} (test_ok : SelectTest P X Y test)
    (a : ℕ) (W : Fin n → Fin (radix P n)) (hn : 2 ≤ n) (space : n^3+2 < radix P n)
    (fit : a+n < radix P n) (words : ∀ i : Fin n, s.mem (a+i.val) = (W i).val)
    (i : ℕ) (hi : i < n) (v : Data) (u : ℕ → Fin (radix P n))
    (idx : v.reg 25 = 0+i) (last : v.reg 26 = 0+n-1) (one : v.reg 1 = 1)
    (inv : SelectInv s a W i v) :
    ∃ c z, Exec P X Y u (selectBody test) v c z ∧ 0 ≤ c ∧ c ≤ 100*n+7 ∧
      z.reg 25 = 0+i ∧ z.reg 26 = 0+n-1 ∧ z.reg 1 = 1 ∧
      SelectInv s a W (i+1) (z.write (radix P n) 25 (0+i+1)) := by
  let j : Fin n := ⟨i,hi⟩
  obtain ⟨vk,vm,vr,sel⟩ := inv
  have read : v.mem (a+i) = (W j).val := by rw [vm]; exact words j
  obtain ⟨d,load,dm,dk,d22,d29⟩ := select_load P X Y u v a i (W j).val hn space
    (by omega) (W j).isLt vr (by omega) read
  have db : Base n d := ⟨(dk 0 (by decide) (by decide)).trans vr.1.1,
    (dk 1 (by decide) (by decide)).trans one,(dk 9 (by decide) (by decide)).trans vr.1.2.2⟩
  have sq : 0 < n^2 := by have := Nat.le_self_pow (show 2 ≠ 0 by decide) n; omega
  obtain ⟨c,hc,e,check,em,ek,eq⟩ := test_ok d (dropTape u 3) ((W j).val % n^2)
    (Nat.mod_lt _ sq) db d22
  have eb : Base n e := ⟨(ek 0 (by decide)).trans db.1,
    (ek 1 (by decide)).trans db.2.1,(ek 9 (by decide)).trans db.2.2⟩
  obtain ⟨l,hl,z,upd,zm,zk,out⟩ :=
    select_update P X Y (dropTape (dropTape u 3) c) e W j hn space eb
      (by rw [ek 24 (by decide),dk 24 (by decide) (by decide)]; exact sel)
      ((ek 28 (by decide)).trans ((dk 28 (by decide) (by decide)).trans vr.2.2.2))
      ((ek 29 (by decide)).trans d29) ((ek 22 (by decide)).trans d22) eq
  have keep (r : ℕ) (hr : r < 2 ∨ r = 9 ∨ 21 < r) (r22 : r ≠ 22) (r24 : r ≠ 24)
      (r29 : r ≠ 29) : z.reg r = v.reg r :=
    (zk r r24).trans ((ek r hr).trans (dk r r22 r29))
  have same (r : ℕ) (hr : r < 2 ∨ r = 9 ∨ 21 < r) (r22 : r ≠ 22) (r24 : r ≠ 24)
      (r25 : r ≠ 25) (r29 : r ≠ 29) :
      (z.write (radix P n) 25 (0+i+1)).reg r = v.reg r :=
    (show (z.write (radix P n) 25 (0+i+1)).reg r = z.reg r from if_neg r25).trans
      (keep r hr r22 r24 r29)
  refine ⟨3+(c+l),z,.seq load (.seq check upd),Nat.zero_le _,by omega,
    (keep 25 (by decide) (by decide) (by decide) (by decide)).trans idx,
    (keep 26 (by decide) (by decide) (by decide) (by decide)).trans last,
    (zk 1 (by decide)).trans eb.2.1,?_,zm.trans (em.trans (dm.trans vm)),?_,out⟩
  · intro r hr
    exact (same r (by omega) (by omega) (by omega) (by omega) (by omega)).trans (vk r hr)
  · unfold SelectRegs Base
    rw [same 0 (by decide) (by decide) (by decide) (by decide) (by decide),
      same 1 (by decide) (by decide) (by decide) (by decide) (by decide),
      same 9 (by decide) (by decide) (by decide) (by decide) (by decide),
      same 23 (by decide) (by decide) (by decide) (by decide) (by decide),
      same 27 (by decide) (by decide) (by decide) (by decide) (by decide),
      same 28 (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact vr

theorem primeSelect_correct (a : ℕ) (W : Fin n → Fin (radix P n)) (hn : 2 ≤ n)
    (space : n^3+2 < radix P n) (fit : a+n < radix P n) (base : Base n s) (ra : s.reg 23 = a)
    (words : ∀ i : Fin n, s.mem (a+i.val) = (W i).val) :
    ∃ c ≤ 200*n^2, ∃ z, Exec P X Y tape primeSelectCmd s c z ∧ z.mem = s.mem ∧
      Stable s z 29 ∧ z.reg 2 = primeChoice W := by
  obtain ⟨d,setup,ds,dm,dr,d24,d25,d26⟩ := select_setup P X Y tape s a hn space base ra
  have init : SelectInv s a W 0 d := ⟨ds,dm,dr,.inl ⟨d24,fun _ _ => Nat.zero_le _⟩⟩
  have test : SelectTest P X Y primeCmd := fun v u p => prime_correct P X Y u v p hn space
  obtain ⟨c,v,loop,_,hc,_,_,_,vs,vm,vr,sel⟩ :=
    exec_range_bounds P X Y (dropTape tape 7) d (selectBody primeCmd) (SelectInv s a W)
      (fun _ => 0) (fun _ => 100*n+7) (cur := 25) (last := 26) (one := 1)
      (base := 0) (m := n) (by decide) (by decide) (by omega) (by omega)
      d25 d26 dr.1.2.1 init (select_step P X Y s test a W hn space fit words)
  refine ⟨7+(c+1),?_,_,.seq setup (.seq loop (.prim (.bin 2 .add 24 9))),vm,?_,?_⟩
  · rw [rangeCost_const,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 100,← pow_two] at hc
    have le := Nat.le_self_pow (show 2 ≠ 0 by decide) n
    omega
  · intro j hj
    exact (show (v.write (radix P n) 2 (v.reg 24 + v.reg 9)).reg j = v.reg j
      from if_neg (by omega)).trans (vs j hj)
  · change (v.reg 24 + v.reg 9) % radix P n = _
    rw [vr.1.2.2,Nat.add_zero,select_done sel,
      Nat.mod_eq_of_lt ((primeChoice_lt hn).trans (select_space hn space))]

end XYSort.RAM.WT
end

-- Solutions.PrimeProduct
section
namespace XYSort.RAM.WT
open PrefixHash Finset MS
variable {n : ℕ}
private def partialMod (x : Tape (primes n)) (k : ℕ) :=
  ∏ i ∈ univ.filter (fun i : Fin 40 => i.val < k), (x i).val

private theorem partialMod_le (x : Tape (primes n)) (k : ℕ) :
    partialMod x k ≤ n^60 :=
  (Nat.le_of_dvd (modulus_pos x)
    (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _))).trans (modulus_le x)

private theorem partialMod_step (x : Tape (primes n)) (k : ℕ) (hk : k < 40) :
    partialMod x (k+1) = (x ⟨k,hk⟩).val * partialMod x k := by
  have e : univ.filter (fun i : Fin 40 => i.val < k+1) =
      insert ⟨k,hk⟩ (univ.filter (fun i : Fin 40 => i.val < k)) := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff]
    omega
  rw [partialMod,e,prod_insert (by simp)]
  rfl

private theorem partialMod_full (x : Tape (primes n)) : partialMod x 40 = modulus x := by
  rw [partialMod,filter_true_of_mem (fun i _ => i.isLt)]
  rfl

private def productStable (s z : Data) :=
  ∀ j, j < 2 ∨ j = 9 ∨ 39 < j ∧ j ≠ 46 → z.reg j = s.reg j

private theorem product_base {s z : Data} (base : Base n s) (st : productStable s z) :
    Base n z := ⟨(st 0 (by decide)).trans base.1,(st 1 (by decide)).trans base.2.1,
      (st 9 (by decide)).trans base.2.2⟩

private def productInv (s : Data) (x : Tape (primes n)) (i : ℕ) (z : Data) :=
  z.mem = s.mem ∧ productStable s z ∧ z.reg 46 = partialMod x i

variable (P : Program) (X Y : Fin n → ℝ)
private theorem product_body
    (s : Data) (a : ℕ) (W : Fin 40 → Fin n → Fin (radix P n)) (x : Tape (primes n))
    (hn : 2 ≤ n) (space : n^60+3 < radix P n) (fit : a+40*n < radix P n)
    (base : Base n s) (ra : s.reg 50 = a)
    (words : ∀ (i : Fin 40) (j : Fin n), s.mem (a+i.val*n+j.val) = (W i j).val)
    (choices : ∀ i, primeChoice (W i) = (x i).val)
    (i : ℕ) (hi : i < 40) (v : Data) (w : ℕ → Fin (radix P n))
    (cur : v.reg 38 = 0+i) (last : v.reg 39 = 0+40-1) (one : v.reg 1 = 1)
    (inv : productInv s x i v) :
    ∃ t b, Exec P X Y w productBody v t b ∧ 0 ≤ t ∧ t ≤ 200*n^2+3 ∧
      b.reg 38 = 0+i ∧ b.reg 39 = 0+40-1 ∧ b.reg 1 = 1 ∧
      productInv s x (i+1) (b.write (radix P n) 38 (0+i+1)) := by
  obtain ⟨vm,vs,vr⟩ := inv
  have vb := product_base base vs
  have va := (vs 50 (by decide)).trans ra
  have addr : a+i*n+n < radix P n := by
    have m := Nat.mul_le_mul_right n (show i+1 ≤ 40 by omega)
    rw [Nat.succ_mul] at m
    omega
  have grow := Nat.pow_le_pow_right (show 0 < n by omega) (show 3 ≤ 60 by decide)
  have row : i*n < radix P n := by omega
  have ptr : a+i*n < radix P n := by omega
  let d := calculate P X Y w v groupAddress
  have daddr : d.reg 23 = a+i*n := by
    simp [d,groupAddress,calculate,Prim.eval,Data.write,Op.eval,cur,vb.1,va,
      Nat.mod_eq_of_lt row,Nat.mod_eq_of_lt ptr]
  have db : Base n d := ⟨vb.1,vb.2.1,vb.2.2⟩
  have dw (j : Fin n) : d.mem (a+i*n+j.val) = (W ⟨i,hi⟩ j).val := by
    change v.mem _ = _
    rw [vm]
    exact words ⟨i,hi⟩ j
  obtain ⟨c,hc,z,step,zm,zs,z2⟩ := primeSelect_correct P X Y (dropTape w 2) d (a+i*n) (W ⟨i,hi⟩)
    hn (by omega) addr db daddr dw
  have z46 : z.reg 46 = partialMod x i := (zs _ (by decide)).trans vr
  have mult : primeChoice (W ⟨i,hi⟩) * partialMod x i = partialMod x (i+1) := by
    rw [choices,partialMod_step x i hi]
  have cap : partialMod x (i+1) < radix P n := (partialMod_le x _).trans_lt (by omega)
  refine ⟨2+(c+1),_,.seq (straight_exec P X Y groupAddress w v)
    (.seq step (.prim (.bin 46 .mul 2 46))),Nat.zero_le _,by omega,
    (zs 38 (by decide)).trans cur,(zs 39 (by decide)).trans last,(zs 1 (by decide)).trans one,
    zm.trans vm,?_,?_⟩
  · intro j hj
    have zd := zs j (by omega)
    have dv : d.reg j = v.reg j := by
      simp [d,groupAddress,calculate,Prim.eval,Data.write,show j ≠ 23 by omega]
    simp only [Data.write,Prim.eval,show j ≠ 38 by omega,show j ≠ 46 by omega,if_false,
      zd,dv,vs j hj]
  · simp [Data.write,Prim.eval,Op.eval,z2,z46,mult,Nat.mod_eq_of_lt cap]

theorem primeProduct_correct
    (tape : ℕ → Fin (radix P n)) (s : Data) (a : ℕ)
    (W : Fin 40 → Fin n → Fin (radix P n)) (x : Tape (primes n))
    (hn : 2 ≤ n) (space : n^60+3 < radix P n) (fit : a+40*n < radix P n)
    (base : Base n s) (ra : s.reg 50 = a)
    (words : ∀ (i : Fin 40) (j : Fin n), s.mem (a+i.val*n+j.val) = (W i j).val)
    (choices : ∀ i, primeChoice (W i) = (x i).val) :
    ∃ u ≤ 10000*n^2, ∃ z, Exec P X Y tape primeProductCmd s u z ∧ z.mem = s.mem ∧
      Base n z ∧ (∀ j, j < 2 ∨ j = 9 ∨ 39 < j ∧ j ≠ 46 → z.reg j = s.reg j) ∧
      z.reg 46 = modulus x := by
  let r := calculate P X Y tape s productSetup
  have size : 0+40 < radix P n := by omega
  have f1 : 1 < radix P n := by omega
  have f39 : 39 < radix P n := by omega
  have r38 : r.reg 38 = 0 := by simp [r,productSetup,calculate,Prim.eval,Data.write]
  have r39 : r.reg 39 = 0+40-1 := by
    simp [r,productSetup,calculate,Prim.eval,Data.write,Nat.mod_eq_of_lt f39]
  have inv : productInv s x 0 r := by
    refine ⟨rfl,?_,?_⟩
    · intro j hj
      simp [r,productSetup,calculate,Prim.eval,Data.write,show j ≠ 38 by omega,
        show j ≠ 39 by omega,show j ≠ 46 by omega]
    · simp [r,productSetup,calculate,Prim.eval,Data.write,partialMod,Nat.mod_eq_of_lt f1]
  obtain ⟨u,z,loop,_,cost,_,_,_,mem,st,out⟩ := exec_range_bounds
    (cur := 38) (last := 39) (one := 1) (base := 0) (m := 40)
    P X Y (dropTape tape 3) r productBody (productInv s x)
    (fun _ => 0) (fun _ => 200*n^2+3) (by decide) (by decide) (by decide) size
    r38 r39 base.2.1 inv (product_body P X Y s a W x hn space fit base ra words choices)
  rw [rangeCost_const] at cost
  have sq : 4 ≤ n^2 := Nat.pow_le_pow_left hn 2
  exact ⟨3+u,by omega,z,.seq (straight_exec P X Y productSetup tape s) loop,
    mem,product_base base st,st,out.trans (partialMod_full x)⟩

theorem primeProduct_safe : ClockSafe primeProductCmd := by unfold ClockSafe; decide +kernel

theorem primeProduct_det : ClockDeterministic primeProductCmd := by
  unfold ClockDeterministic
  decide +kernel

end XYSort.RAM.WT
end

-- Solutions.PrimeLaw
section
namespace XYSort.RAM.WT
open Finset PrefixHash
variable {n B : ℕ}
private theorem prime_sq_bound (hn : 1 < n) (p : primes n) : p.val < n^2 := by
  apply (mem_Icc.mp (mem_filter.mp p.property).1).2.trans_lt
  rw [Nat.sqrt_lt,← pow_add]
  exact Nat.pow_lt_pow_right hn (by decide)

private theorem swap_lt (hn : 1 < n) (p q : primes n) (a : ℕ) :
    Equiv.swap p.val q.val (a % n^2) < n^2 := by
  rw [Equiv.swap_apply_def]
  split
  · exact prime_sq_bound hn q
  split
  · exact prime_sq_bound hn p
  · exact Nat.mod_lt _ (by positivity)

private theorem swap_below (hn : 1 < n) (p q : primes n) (a : Fin B)
    (ha : a.val < (B-1)/n^2*n^2) :
    n^2*(a.val/n^2) + Equiv.swap p.val q.val (a.val % n^2) < (B-1)/n^2*n^2 := by
  have h := (Nat.div_lt_iff_lt_mul (by positivity : 0 < n^2)).mpr ha
  have le := Nat.mul_le_mul_left (n^2) (show a.val/n^2+1 ≤ (B-1)/n^2 from h)
  rw [Nat.mul_succ,Nat.mul_comm (n^2) ((B-1)/n^2)] at le
  exact (Nat.add_lt_add_left (swap_lt hn p q _) _).trans_le le

/-- Exchange p and q independently in every complete block below the cutoff.
The unused end of the alphabet is fixed pointwise. -/
private def swapWord (hn : 1 < n) (p q : primes n) (a : Fin B) : Fin B :=
  if h : a.val < (B-1)/n^2*n^2 then
    ⟨n^2*(a.val/n^2) + Equiv.swap p.val q.val (a.val % n^2),by
      have hd := Nat.mul_div_le (B-1) (n^2)
      rw [Nat.mul_comm] at hd
      have hi := swap_below hn p q a h
      omega⟩
  else a

private theorem swap_spec (hn : 1 < n) (p q : primes n) (a : Fin B)
    (ha : a.val < (B-1)/n^2*n^2) :
    (swapWord hn p q a).val < (B-1)/n^2*n^2 ∧
    (swapWord hn p q a).val / n^2 = a.val / n^2 ∧
    (swapWord hn p q a).val % n^2 = Equiv.swap p.val q.val (a.val % n^2) := by
  rw [swapWord,dif_pos ha]
  refine ⟨swap_below hn p q a ha,?_,?_⟩
  · simp only [Nat.mul_add_div (by positivity : 0 < n^2),Nat.div_eq_of_lt (swap_lt hn p q a.val),
      add_zero]
  · simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt (swap_lt hn p q a.val)]

private theorem swap_involution (hn : 1 < n) (p q : primes n) :
    Function.Involutive (swapWord (B:=B) hn p q) := by
  intro a
  by_cases ha : a.val < (B-1)/n^2*n^2
  · obtain ⟨h,d,r⟩ := swap_spec hn p q a ha
    apply Fin.ext
    rw [swapWord,dif_pos h]
    simp only [d,r,Equiv.swap_apply_self,Nat.div_add_mod]
  · simp only [swapWord,dif_neg ha]

private def swapGroup (hn : 1 < n) (p q : primes n) : Equiv.Perm (Fin n → Fin B) :=
  Equiv.arrowCongr (Equiv.refl _) (swap_involution hn p q).toPerm

private theorem swap_indices (hn : 1 < n) (p q : primes n) (W : Fin n → Fin B) :
    primeIndices (swapGroup hn p q W) = primeIndices W := by
  ext i
  simp only [primeIndices,mem_filter,mem_univ,true_and]
  change ((swapWord hn p q (W i)).val < _ ∧ (swapWord hn p q (W i)).val % _ ∈ _) ↔ _
  by_cases hi : (W i).val < (B-1)/n^2*n^2
  · obtain ⟨h,_,r⟩ := swap_spec hn p q (W i) hi
    simp only [h,hi,true_and,r,Equiv.swap_apply_def]
    split
    next e => rw [e]; exact iff_of_true q.property p.property
    split
    next e => rw [e]; exact iff_of_true p.property q.property
    · rfl
  · rw [swapWord,dif_neg hi]

def choiceFiber (B : ℕ) (p : primes n) : Finset (Fin n → Fin B) :=
  univ.filter fun W => (primeIndices W).Nonempty ∧ primeChoice W = p.val

theorem mem_choiceFiber {W : Fin n → Fin B} {p : primes n} :
    W ∈ choiceFiber B p ↔ (primeIndices W).Nonempty ∧ primeChoice W = p.val := by
  simp [choiceFiber]

theorem primeChoice_mem {W : Fin n → Fin B} (h : (primeIndices W).Nonempty) :
    primeChoice W ∈ primes n := by
  rw [primeChoice,dif_pos h]
  exact (mem_filter.mp ((primeIndices W).max'_mem h)).2.2

/-- Exchanging two primes preserves the last accepted index. -/
theorem choiceFiber_equal (hn : 1 < n) (B : ℕ) (p q : primes n) :
    (choiceFiber B p).card = (choiceFiber B q).card := by
  apply card_equiv (swapGroup hn p q)
  intro W
  rw [mem_choiceFiber,mem_choiceFiber]
  unfold primeChoice
  rw [swap_indices]
  by_cases h : (primeIndices W).Nonempty
  · let i := (primeIndices W).max' h
    have hi : (W i).val < (B-1)/n^2*n^2 := (mem_filter.mp ((primeIndices W).max'_mem h)).2.1
    simp only [h,true_and,dif_pos]
    change (W i).val % n^2 = p.val ↔ (swapWord hn p q (W i)).val % n^2 = q.val
    rw [(swap_spec hn p q (W i) hi).2.2]
    have inj := (Equiv.swap p.val q.val).injective.eq_iff (a := (W i).val % n^2) (b := p.val)
    rw [Equiv.swap_apply_left] at inj
    exact inj.symm
  · simp [h]

/-- Uniformity conditioned on acceptance, in a form that also handles
an alphabet too small to contain any complete block. -/
theorem choiceFiber_card (hn : 1 < n) (B : ℕ) (p : primes n) :
    (primes n).card * (choiceFiber B p).card =
    (univ.filter fun W : Fin n → Fin B => (primeIndices W).Nonempty).card := by
  have union : (univ.filter fun W : Fin n → Fin B => (primeIndices W).Nonempty) =
      univ.biUnion (fun q : primes n => choiceFiber B q) := by
    ext W
    rw [mem_biUnion,mem_filter]
    constructor
    · rintro ⟨_,h⟩
      exact ⟨⟨primeChoice W,primeChoice_mem h⟩,mem_univ _,mem_choiceFiber.mpr ⟨h,rfl⟩⟩
    · rintro ⟨q,_,h⟩
      exact ⟨mem_univ _,(mem_choiceFiber.mp h).1⟩
  rw [union,card_biUnion]
  · have eq : ∀ q : primes n, (choiceFiber B q).card = (choiceFiber B p).card :=
      fun q => choiceFiber_equal hn B q p
    simp only [eq,sum_const,card_univ,Fintype.card_coe,smul_eq_mul]
  · intro q _ r _ neq
    apply disjoint_left.mpr
    intro W hq hr
    exact neq (Subtype.ext ((mem_choiceFiber.mp hq).2.symm.trans (mem_choiceFiber.mp hr).2))

/-- The preimage of a prime-tape event, restricted to tapes where
every group has an accepted word. -/
def primeEvent (B : ℕ) (bad : Finset (Tape (primes n))) :
    Finset (Fin 40 → Fin n → Fin B) :=
  bad.biUnion fun x => Fintype.piFinset (fun i => choiceFiber B (x i))

theorem primeEvent_card (hn : 1 < n) (B : ℕ) (p : primes n) (bad : Finset (Tape (primes n))) :
    (primeEvent B bad).card = bad.card * (choiceFiber B p).card ^ 40 := by
  unfold primeEvent
  rw [card_biUnion]
  · have eq : ∀ q : primes n, (choiceFiber B q).card = (choiceFiber B p).card :=
      fun q => choiceFiber_equal hn B q p
    simp only [Fintype.card_piFinset,eq,prod_const,card_univ,Fintype.card_fin,sum_const,smul_eq_mul]
  · intro x _ y _ neq
    apply disjoint_left.mpr
    intro W hx hy
    apply neq
    funext i
    exact Subtype.ext ((mem_choiceFiber.mp (Fintype.mem_piFinset.mp hx i)).2.symm.trans
      (mem_choiceFiber.mp (Fintype.mem_piFinset.mp hy i)).2)

theorem primeEvent_bound (hn : 1 < n) (hb : 0 < B) (hp : (primes n).Nonempty)
    (bad : Finset (Tape (primes n))) :
    ((primeEvent B bad).card:ℝ) / Fintype.card (Fin 40 → Fin n → Fin B) ≤
    (bad.card:ℝ) / Fintype.card (Tape (primes n)) := by
  obtain ⟨a,ha⟩ := hp
  let p : primes n := ⟨a,ha⟩
  have : Nonempty (Fin B) := ⟨⟨0,hb⟩⟩
  have : Nonempty (primes n) := ⟨p⟩
  have hw : 0 < (Fintype.card (Fin 40 → Fin n → Fin B):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hx : 0 < (Fintype.card (Tape (primes n)):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply (div_le_div_iff₀ hw hx).mpr
  have count : (primeEvent B bad).card * Fintype.card (Tape (primes n)) ≤
      bad.card * Fintype.card (Fin 40 → Fin n → Fin B) := by
    rw [primeEvent_card hn B p,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,
      Fintype.card_fun,Fintype.card_fin,Nat.mul_assoc,Nat.mul_comm (_ ^ 40),
      ← mul_pow,choiceFiber_card hn B p]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_le_univ _) _)
  exact_mod_cast count

/-- Any bad event for forty independent uniform prime choices lifts to
an event on the actual random words. The only additional error is that
some block of n trials contains no acceptable word. -/
theorem primeTape_law (hn : 1 < n) (hb : 0 < B) (hp : (primes n).Nonempty)
    (bad : Finset (Tape (primes n))) {ε δ : ℝ}
    (miss : ((univ.filter fun W : Fin 40 → Fin n → Fin B =>
      ∃ i, ¬ (primeIndices (W i)).Nonempty).card : ℝ) /
        Fintype.card (Fin 40 → Fin n → Fin B) ≤ ε)
    (prob : (bad.card:ℝ) / Fintype.card (Tape (primes n)) ≤ δ) :
    ∃ fail : Finset (Fin 40 → Fin n → Fin B),
      (fail.card : ℝ) / Fintype.card (Fin 40 → Fin n → Fin B) ≤ ε+δ ∧
      ∀ W ∉ fail, ∃ x : Tape (primes n), x ∉ bad ∧
        ∀ i, (primeIndices (W i)).Nonempty ∧ primeChoice (W i) = (x i).val := by
  let empty := univ.filter fun W : Fin 40 → Fin n → Fin B => ∃ i, ¬ (primeIndices (W i)).Nonempty
  refine ⟨empty ∪ primeEvent B bad,?_,?_⟩
  · have h := (Nat.cast_le (α:=ℝ)).mpr (card_union_le empty (primeEvent B bad))
    rw [Nat.cast_add] at h
    refine (div_le_div_of_nonneg_right h (by positivity)).trans ?_
    rw [add_div]
    exact add_le_add miss ((primeEvent_bound hn hb hp bad).trans prob)
  · intro W hw
    have accept (i : Fin 40) : (primeIndices (W i)).Nonempty := by
      by_contra h
      exact hw (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,i,h⟩))
    let x : Tape (primes n) := fun i => ⟨primeChoice (W i),primeChoice_mem (accept i)⟩
    refine ⟨x,?_,fun i => ⟨accept i,rfl⟩⟩
    intro hx
    exact hw (mem_union_right _ (mem_biUnion.mpr ⟨x,hx,
      Fintype.mem_piFinset.mpr fun i => mem_choiceFiber.mpr ⟨accept i,rfl⟩⟩))

end XYSort.RAM.WT
end

-- Solutions.PrimeTrial
section
namespace XYSort
open Finset
open scoped Classical
variable {ι α : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [DecidableEq α]
theorem fiber_fraction (i : ι) (f : X i → α) (d : α) :
    ((univ.filter fun w : ∀ j, X j => f (w i) ≠ d).card:ℝ) / Fintype.card (∀ j, X j) =
    ((univ.filter fun w => f w ≠ d).card:ℝ) / Fintype.card (X i) := by
  let Y := ∀ j : {j // j ≠ i}, X j
  let e := Equiv.piSplitAt i X
  have cnt : (univ.filter fun w : ∀ j, X j => f (w i) ≠ d).card =
      (univ.filter fun w => f w ≠ d).card * Fintype.card Y := by
    rw [card_filter,card_filter,sum_mul]
    refine (Equiv.sum_comp e (fun w => if f w.1 ≠ d then (1:ℕ) else 0)).trans ?_
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro w _
    change (∑ _x : Y, if f w ≠ d then (1:ℕ) else 0) = _
    simp only [sum_const,card_univ,smul_eq_mul]
    exact Nat.mul_comm _ _
  have pos : (Fintype.card Y:ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [cnt,Fintype.card_congr e,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul]
  exact mul_div_mul_right _ _ pos

end XYSort
end

-- Solutions.PrimeMiss
section
namespace XYSort.RAM.WT
open Finset Filter PrefixHash
variable {n B : ℕ}
/-- Whole blocks of length n² give a distinct valid word for every
pair consisting of a block index and a prime in the sampling interval. -/
private theorem valid_word_count (hn : 2 ≤ n) (B : ℕ) :
    (primes n).card * ((B-1)/n^2) ≤
      (univ.filter fun x : Fin B => x.val < (B-1)/n^2*n^2 ∧
        x.val % n^2 ∈ primes n).card := by
  have hn' : 0 < n := by omega
  have htop : Nat.sqrt (n^3) < n^2 := by
    apply (Nat.pow_lt_pow_iff_left (show 2 ≠ 0 by decide)).mp
    rw [sq (Nat.sqrt _),← pow_mul]
    exact (Nat.sqrt_le _).trans_lt (Nat.pow_lt_pow_right hn (by decide))
  let A := ↥(primes n) × Fin ((B-1)/n^2)
  have small (z : A) : z.1.val < n^2 :=
    (mem_Icc.mp (mem_filter.mp z.1.property).1).2.trans_lt htop
  have fits (z : A) : z.1.val + z.2.val * n^2 < (B-1)/n^2*n^2 := by
    have step := Nat.mul_le_mul_right (n^2) (show z.2.val+1 ≤ (B-1)/n^2 from z.2.isLt)
    rw [Nat.succ_mul] at step
    have := small z
    omega
  let f : A → Fin B := fun z =>
    ⟨z.1.val + z.2.val * n^2,(fits z).trans_le
      ((Nat.div_mul_le_self (B-1) _).trans (Nat.sub_le _ _))⟩
  have rem (z : A) : (f z).val % n^2 = z.1.val :=
    (Nat.add_mul_mod_self_right _ _ _).trans (Nat.mod_eq_of_lt (small z))
  have quo (z : A) : (f z).val / n^2 = z.2.val := by
    change (z.1.val + z.2.val * n^2) / n^2 = _
    rw [Nat.add_mul_div_right _ _ (by positivity : 0 < n^2),
      Nat.div_eq_of_lt (small z),zero_add]
  rw [show (primes n).card * ((B-1)/n^2) = (univ : Finset A).card by
    simp [A,Fintype.card_prod]]
  apply card_le_card_of_injOn f
  · intro z _
    exact mem_filter.mpr ⟨mem_univ _,fits z,(rem z).symm ▸ z.1.property⟩
  · intro x _ y _ h
    exact Prod.ext (Subtype.ext ((rem x).symm.trans (h ▸ rem y)))
      (Fin.ext ((quo x).symm.trans (h ▸ quo y)))

private theorem prime_supply (hn : 2 ≤ n)
    (hp : n^3 ≤ (12 * ell n * (primes n).card)^2)
    (hl : (12*36)^2 * (ell n)^4 ≤ n) :
    36 * ell n * n ≤ (primes n).card := by
  have he : 0 < ell n := Nat.clog_pos (by decide) (by omega)
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 12 * ell n)
  apply (Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)).mp
  calc
    _ = (12*36)^2 * (ell n)^4 * n^2 := by ring
    _ ≤ n * n^2 := Nat.mul_le_mul_right _ hl
    _ = n^3 := by ring
    _ ≤ _ := hp

private theorem prime_group_miss (hn : 2 ≤ n) (hB : n^4+3 ≤ B)
    (hp : 36 * ell n * n ≤ (primes n).card) :
    ((univ.filter fun W : Fin n → Fin B => ¬ (primeIndices W).Nonempty).card : ℝ) /
      Fintype.card (Fin n → Fin B) ≤ 1 / (n:ℝ)^9 := by
  have np : 0 < n := by omega
  have bp : 0 < B := by omega
  let : NeZero B := ⟨bp.ne'⟩
  let valid := fun (_ : Fin n) (x : Fin B) =>
    x.val < (B-1)/n^2*n^2 ∧ x.val % n^2 ∈ primes n
  let C := (univ.filter fun x : Fin B => x.val < (B-1)/n^2*n^2 ∧
    x.val % n^2 ∈ primes n).card
  have half : B ≤ 2 * ((B-1)/n^2*n^2) := by
    have big : 2*n^2 ≤ n^4 := by
      rw [show n^4 = n^2 * n^2 by ring]
      exact Nat.mul_le_mul_right _ (hn.trans (Nat.le_self_pow (by decide) n))
    have h : B-1 < (B-1)/n^2*n^2 + n^2 := Nat.lt_div_mul_add (by positivity)
    omega
  have many : 18 * ell n * B ≤ n * C := by
    calc
      _ ≤ 18 * ell n * (2 * ((B-1)/n^2*n^2)) := Nat.mul_le_mul_left _ half
      _ = n * (36 * ell n * n * ((B-1)/n^2)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hp).trans (valid_word_count hn B))
  have mass : 18 * (ell n:ℝ) ≤
      ∑ i, ((univ.filter (valid i)).card : ℝ) / Fintype.card (Fin B) := by
    change _ ≤ ∑ _ : Fin n, (C:ℝ) / Fintype.card (Fin B)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Fintype.card_fin,
      ← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact_mod_cast many
  have tail := comparison_tail valid 0 _ mass
  have sub : (univ.filter fun W : Fin n → Fin B => ¬ (primeIndices W).Nonempty) ⊆
      (univ.filter fun W : Fin n → Fin B => (univ.filter fun i => valid i (W i)).card ≤ 0) := by
    intro W hw
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change (primeIndices W).card ≤ 0
    rw [not_nonempty_iff_eq_empty.mp (mem_filter.mp hw).2,card_empty]
  apply le_trans (b := Real.exp ((↑(0:ℕ):ℝ) - 18 * ell n / 2))
  · apply (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr
    exact (Nat.cast_le.mpr (card_le_card sub)).trans tail
  · rw [one_div,← Real.exp_log (pow_pos (by positivity : (0:ℝ) < n) 9),
      ← Real.exp_neg,Real.log_pow,Real.exp_le_exp]
    push_cast
    linarith only [(parameter_bounds hn).2.2.2]

/-- Each of the forty groups scans n independent words. The event of
having to use the nonprime fallback in even one group costs at most n⁻⁸. -/
theorem eventually_prime_miss :
    ∀ᶠ n : ℕ in atTop, ∀ B : ℕ, n^4+3 ≤ B →
      ((univ.filter fun W : Fin 40 → Fin n → Fin B =>
        ∃ i, ¬ (primeIndices (W i)).Nonempty).card : ℝ) /
        Fintype.card (Fin 40 → Fin n → Fin B) ≤ 1 / (n:ℝ)^8 := by
  filter_upwards [eventually_ge_atTop 40, eventually_prime_list_lower,
    eventually_polylog ((12*36)^2) 4 (by positivity)] with n hn hp hl
  intro B hB
  have n2 : 2 ≤ n := by omega
  have np : 0 < n := by omega
  have bp : 0 < B := by omega
  let : NeZero B := ⟨bp.ne'⟩
  let T := Fin 40 → Fin n → Fin B
  let bad := fun i : Fin 40 => univ.filter fun W : T => ¬ (primeIndices (W i)).Nonempty
  have one (i : Fin 40) : ((bad i).card:ℝ) / Fintype.card T ≤ 1 / (n:ℝ)^9 := by
    have e := fiber_fraction (X := fun _ : Fin 40 => Fin n → Fin B)
      i (fun w => decide (primeIndices w).Nonempty) true
    have t := prime_group_miss n2 hB (prime_supply n2 hp hl)
    simp only [ne_eq,decide_eq_true_eq] at e
    exact e.le.trans t
  have sub : (univ.filter fun W : T => ∃ i, ¬ (primeIndices (W i)).Nonempty) ⊆
      univ.biUnion bad := by
    intro W hw
    obtain ⟨hu,i,hi⟩ := mem_filter.mp hw
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hu,hi⟩⟩
  have cnt := (card_le_card sub).trans card_biUnion_le
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr cnt) (by positivity)).trans
  rw [Nat.cast_sum,div_eq_mul_inv,sum_mul]
  apply (sum_le_sum (fun i _ => one i)).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_div_assoc,mul_one]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul,show (n:ℝ)^9 = n * (n:ℝ)^8 by ring]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity)

end XYSort.RAM.WT
end

-- Solutions.GoodPrime
section
namespace XYSort.RAM.WT
open Finset Filter PrefixHash
/-- The product returned by the forty bounded scans separates every
same-length pair of prefixes in each of the two representations. -/
theorem eventually_prime_product :
    ∀ᶠ n : ℕ in atTop, ∀ {B d : ℕ} {v : Cell n → ℕ}, n^4+3 ≤ B → ReliablePrefixes v d →
      ∃ fail : Finset (Fin 40 → Fin n → Fin B),
        (fail.card : ℝ) / Fintype.card (Fin 40 → Fin n → Fin B) ≤
          1 / (n:ℝ)^8 + 1 / (n:ℝ)^8 ∧
        ∀ W ∉ fail, ∃ x : Tape (primes n),
          (∀ i, (primeIndices (W i)).Nonempty ∧ primeChoice (W i) = (x i).val) ∧
          (∏ i, primeChoice (W i)) = modulus x ∧
          0 < modulus x ∧ modulus x ≤ n^60 ∧ ExactPrefixes v (d+3) (modulus x) ∧
          ∀ (b : Bool) (S : Finset (Cell n)) (p : Cell n) (H : Finset ℕ),
            let f := Trie.reprValues v (d+3) b
            Trie.search (Trie.productAsk (modulus x) (S.image f) (d+3) (f p))
              (Trie.candidates (d+3) (depths (d+3) H)) = Trie.seek (S.image f) (d+3) (f p) H := by
  filter_upwards [eventually_ge_atTop 2,eventually_prime_miss] with n hn miss
  intro B d v hb h
  obtain ⟨hp,bad,prob,valid⟩ := h.product_modulus
  obtain ⟨fail,le,ok⟩ := primeTape_law hn (by omega : 0 < B) hp bad (miss B hb) prob
  refine ⟨fail,le,?_⟩
  intro W hw
  obtain ⟨x,hx,eq⟩ := ok W hw
  exact ⟨x,eq,prod_congr rfl (fun i _ => (eq i).2),valid x hx⟩

end XYSort.RAM.WT
end

-- Solutions.RandomModulus
section
namespace XYSort.RAM.WT
open Finset Filter MS
variable {n B : ℕ}
private def groupWords : (Fin (40*n) → Fin B) ≃ (Fin 40 → Fin n → Fin B) :=
  (finProdFinEquiv.symm.arrowCongr (Equiv.refl _)).trans (Equiv.curry _ _ _)

private theorem groupWords_bad (hb : 0 < B) (slots : (Fin 40 × Fin n) ↪ Fin (500*n))
    (fail : Finset (Fin 40 → Fin n → Fin B)) :
    ∃ bad : Finset (Fin (500*n) → Fin B),
      (bad.card:ℝ) / Fintype.card (Fin (500*n) → Fin B) =
        (fail.card:ℝ) / Fintype.card (Fin 40 → Fin n → Fin B) ∧
      ∀ w ∉ bad, (fun i j => w (slots (i,j))) ∉ fail := by
  let e : (Fin 40 → Fin n → Fin B) ≃ (Fin (40*n) → Fin B) := groupWords.symm
  let f : Fin (40*n) → Fin (500*n) := slots ∘ finProdFinEquiv.symm
  have inj : Function.Injective f := slots.injective.comp finProdFinEquiv.symm.injective
  refine ⟨univ.filter fun w => (w ∘ f) ∈ fail.map e.toEmbedding,?_,?_⟩
  · rw [slots_fraction hb f inj,card_map,Fintype.card_congr e.symm]
  · intro w hw hg
    apply hw
    refine mem_filter.mpr ⟨mem_univ _,mem_map_equiv.mpr ?_⟩
    have eq : e.symm (w ∘ f) = fun i j => w (slots (i,j)) := by
      funext i j
      change w (slots (finProdFinEquiv.symm (finProdFinEquiv (i,j)))) = _
      rw [Equiv.symm_apply_apply]
    rwa [eq]

private theorem random_space {P : Program} (hf : 70 ≤ P.factor) (hn : 4 ≤ n) :
    n^60+3 < radix P n := by
  have pow := radix_power_lt P n (show 61 ≤ P.factor+1 by omega)
  have ge := Nat.le_self_pow (show 60 ≠ 0 by decide) n
  have step := Nat.mul_le_mul_left (n^60) hn
  rw [show n^61 = n^60*n by exact Nat.pow_succ _ _] at pow
  omega

theorem random_safe : ClockSafe randomCmd :=
  (Bool.and_eq_true _ _).mpr ⟨primeFill_safe, primeProduct_safe⟩

private theorem random_exec (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (a : ℕ)
    (x : PrefixHash.Tape (PrefixHash.primes n)) (hn : 4 ≤ n)
    (space : n^60+3 < radix P n) (ha : 0 < a) (fit : a+40*n < radix P n)
    (base : Base n s) (addr : s.reg 50 = a) (one : s.reg 42 = 1)
    (fuel : 11000*n^2 ≤ s.reg 41) (cap : s.reg 41+1 < radix P n)
    (choices : ∀ i, primeChoice (fun j => tape (primeFillPos n (i,j)).val) = (x i).val) :
    ∃ u z, Exec P X Y tape (clockCore randomCmd) s u z ∧ Frame s z a (40*n) ∧ Base n z ∧
      (∀ j, 42 < j → j ≠ 46 → z.reg j = s.reg j) ∧ z.reg 40 = s.reg 40 ∧
      z.reg 42 = 1 ∧ z.reg 41 ≤ s.reg 41 ∧ s.reg 41 ≤ z.reg 41+11000*n^2 ∧
      z.reg 46 = PrefixHash.modulus x := by
  have sq := Nat.le_self_pow (show 2 ≠ 0 by decide) n
  obtain ⟨d,fill,db,dk,d42,spent,frame,words⟩ :=
    primeFill_correct P X Y tape s a (by omega) ha fit base addr one (by omega) cap
  let tail := dropTape tape (280*n+13)
  obtain ⟨t,ht,v,compute,vm,vb,vk,v46⟩ := primeProduct_correct P X Y tail d a
    (fun i j => tape (primeFillPos n (i,j)).val) x (by omega) space fit db
    ((dk 50 (by decide) (by decide)).trans addr) words choices
  obtain ⟨p,z,run,agree,z40,z42,hi,lo⟩ := compute.clock_core_sim primeProduct_safe
    primeProduct_det (.refl _) d42 (by omega) (by omega) tail
  refine ⟨280*n+13+p,z,.seq fill run,?_,?_,?_,
    z40.trans (dk 40 (by decide) (by decide)),z42,by omega,by omega,
    (agree.reg 46 rfl).trans v46⟩
  · intro j hj
    rw [agree.mem,vm,frame _ hj]
  · exact ⟨(agree.reg 0 rfl).trans vb.1,(agree.reg 1 rfl).trans vb.2.1,
      (agree.reg 9 rfl).trans vb.2.2⟩
  · intro j hj ne
    have ord : clockOrdinary j = true := by simp [clockOrdinary]; omega
    rw [agree.reg j ord,vk j (by omega),dk j (by omega) (by omega)]

/-- The bad event depends only on the first 500n tape slots, independent
of the real inputs, the scratch address and the initial clock budget. -/
theorem eventually_random :
    ∀ᶠ n : ℕ in atTop, ∀ (P : Program), 70 ≤ P.factor → ∀ (v : Cell n → ℕ) (d : ℕ),
    ReliablePrefixes v d → ∃ bad : Finset (Words P n (500*n)),
      (bad.card:ℝ) / Fintype.card (Words P n (500*n)) ≤ 1/(n:ℝ)^8 + 1/(n:ℝ)^8 ∧
      ∀ (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)), tapeSlice P n 0 (500*n) tape ∉ bad →
      ∀ (s : Data) (a : ℕ), 0 < a → a+40*n < radix P n → Base n s → s.reg 50 = a →
        s.reg 42 = 1 → 11000*n^2 ≤ s.reg 41 → s.reg 41+1 < radix P n →
        ∃ u z q, Exec P X Y tape (clockCore randomCmd) s u z ∧ Frame s z a (40*n) ∧
          Base n z ∧ (∀ j, 42 < j → j ≠ 46 → z.reg j = s.reg j) ∧ z.reg 40 = s.reg 40 ∧
          z.reg 42 = 1 ∧ z.reg 41 ≤ s.reg 41 ∧ s.reg 41 ≤ z.reg 41+11000*n^2 ∧
          z.reg 46 = q ∧ 0 < q ∧ q ≤ n^60 ∧ PrefixHash.ExactPrefixes v (d+3) q := by
  filter_upwards [eventually_ge_atTop 4,eventually_prime_product] with n hn law
  intro P hf v d reliable
  have room := random_space hf hn
  have low : n^4 ≤ n^60 := Nat.pow_le_pow_right (by omega) (by decide)
  obtain ⟨fail,bound,good⟩ := law (B := radix P n) (by omega) reliable
  obtain ⟨bad,prob,ok⟩ := groupWords_bad (radix_pos P n) (primeFillPos n) fail
  refine ⟨bad,prob.trans_le bound,?_⟩
  intro X Y tape fresh s a ha fit base addr one fuel cap
  obtain ⟨x,choices,_,pos,small,exactness,_⟩ := good _ (ok _ fresh)
  simp only [tapeSlice,Nat.zero_add] at choices
  obtain ⟨u,z,run,fr,bz,keep,z40,z42,hi,lo,z46⟩ :=
    random_exec P X Y tape s a x hn room ha fit base addr one fuel cap (fun i => (choices i).2)
  exact ⟨u,z,PrefixHash.modulus x,run,fr,bz,keep,z40,z42,hi,lo,z46,pos,small,exactness⟩

end XYSort.RAM.WT
end

-- Solutions.PrefixIndex
section
namespace XYSort.RAM.WT
open MS Filter PrefixHash
variable {n : ℕ}
theorem build_safe : ClockSafe build := by
  exact Bool.and_eq_true_iff.mpr ⟨random_safe,model_safe⟩

theorem Ready.move {s z : Data} {a q : ℕ} {A B : Fin n → ℕ} (ok : Ready s a q A B)
    (mem : ∀ i < nextFree n a, z.mem i = s.mem i)
    (reg : ∀ j, j<2 ∨ j=9 ∨ 43≤j ∧ j≤49 → z.reg j=s.reg j) : Ready z a q A B := by
  have le : after n a (ell n) (blocks n) ≤ nextFree n a :=
    (Nat.le_add_right _ (blocks n)).trans ((Nat.le_add_right (second n a) _).trans
      (start_le n (second n a) (ell n) (blocks n)))
  exact ⟨⟨(reg 0 (by decide)).trans ok.base.1,(reg 1 (by decide)).trans ok.base.2.1,
    (reg 9 (by decide)).trans ok.base.2.2⟩,(reg 43 (by decide)).trans ok.r43,
    (reg 44 (by decide)).trans ok.r44,(reg 45 (by decide)).trans ok.r45,
    (reg 46 (by decide)).trans ok.r46,(reg 47 (by decide)).trans ok.r47,
    (reg 49 (by decide)).trans ok.r49,ok.pos,ok.small,
    ok.first.frame (fun i hi => mem i (hi.trans_le le)),ok.shifted.frame mem,ok.exactKeys⟩

private theorem rows_fit {A B : Fin n → ℕ} (hn : 0<n)
    (h : ∀ p, sums A B p < 2^modelBits n) (j : ℕ) (_hj : j < 2*n) :
    rows A B j < 2^modelBits n := by
  unfold rows
  split
  next hj => exact (Nat.le_add_right _ _).trans_lt (h (⟨j,hj⟩,⟨0,hn⟩))
  split
  next hj => exact (Nat.le_add_left _ _).trans_lt (h (⟨0,hn⟩,⟨j-n,hj⟩))
  exact Nat.two_pow_pos _

theorem build_correct :
    ∀ᶠ n : ℕ in atTop, ∀ (P : Program), 70 ≤ P.factor → ∀ (A B : Fin n → ℕ),
      (∀ p, sums A B p < 2^modelBits n) →
      ∃ bad : Finset (Words P n (500*n)), (bad.card:ℝ) / Fintype.card (Words P n (500*n)) ≤
        1/(n:ℝ)^8 + 1/(n:ℝ)^8 ∧
      ∀ (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)), tapeSlice P n 0 (500*n) tape ∉ bad →
      ∀ (s : Data) (l a : ℕ), 0<l → l+40*n≤a → a≤n^5 → Base n s → s.reg 50=l → s.reg 43=a →
        inputArray s a A B → s.reg 42=1 → allowance n ≤ s.reg 41 → s.reg 41+1 < radix P n →
        ∃ u z q, Exec P X Y tape (clockCore build) s u z ∧ Frame s z l (nextFree n a-l) ∧
          z.reg 40=s.reg 40 ∧ z.reg 42=1 ∧ z.reg 41 ≤ s.reg 41 ∧ s.reg 41 ≤ z.reg 41+allowance n ∧
          Ready z a q A B := by
  filter_upwards [eventually_random,eventually_ge_atTop 120000000,modelBits_eventually,
    eventually_primes_nonempty,eventually_prefixes 120000002 (by decide)] with n rnd hn bits ne hash
  intro P hf A B sz
  obtain ⟨V,hv,ok⟩ := hash _ bits.2 sz
  have reliable : ReliablePrefixes (sums A B) (modelBits n) :=
    ⟨ne,V,hv,fun w hw => ⟨ok w hw,Trie.hashed_search w (ok w hw)⟩⟩
  obtain ⟨bad,prob,good⟩ := rnd P hf _ _ reliable
  refine ⟨bad,prob,?_⟩
  intro X Y tape ht s l a hl la ha base r50 r43 src one fuel space
  have sp := radix_power_lt P n (a := 5) (by omega)
  have eq : allowance n = 11000*n^2 + 2000000000000*n^2 := by
    rw [← Nat.add_mul]; rfl
  rw [eq] at fuel
  obtain ⟨u,y,q,ey,fy,by',sy,y40,y42,y41,f,ry,pos,small,keys⟩ :=
    good X Y tape ht s l hl (by omega) base r50 one (by omega) space
  have sr : Source y n a (ell n) (blocks n) (rows A B) := by
    intro k hk j hj
    rw [fy _ (by omega),src k hk j hj]
  obtain ⟨t,cost,d,ed,fd,db,d43,d44,d45,d46,d47,d49,i,j⟩ :=
    model_correct P X Y tape y a q (rows A B) hn hf ha pos small by'.1
      ((sy 43 (by decide) (by decide)).trans r43) ry sr (rows_fit (by omega) sz)
  obtain ⟨p,z,ez,agree,z40,z42,z41,g⟩ := ed.clock_core_sim model_safe model_det (.refl _)
    y42 (by omega) (by omega) (dropTape tape u)
  have zd : Ready d a q A B := ⟨db,d43,d44,d45,d46,d47,d49,pos,small,i,j,keys⟩
  refine ⟨u+p,z,q,.seq ey ez,?_,z40.trans y40,z42,z41.trans y41,?_,
    zd.move (fun i _ => congrFun agree.mem i) ?_⟩
  · intro k hk
    have le : a ≤ nextFree n a := calc
      _ ≤ after n a (ell n) (blocks n) := (Nat.le_add_right _ _).trans (start_le _ _ _ _)
      _ ≤ second n a := Nat.le_add_right _ _
      _ ≤ nextFree n a := (Nat.le_add_right _ _).trans (start_le _ _ _ _)
    rw [agree.mem,fd k (by omega),fy k (by omega)]
  · rw [eq]
    omega
  · intro k hk
    apply agree.reg
    simp only [clockOrdinary,Bool.and_eq_true,bne_iff_ne]
    omega

end XYSort.RAM.WT
end

-- Solutions.LabelSort
section
namespace XYSort.RAM.Label
open Finset
variable {n d : ℕ} [NeZero d]
theorem sample_size_bound (x : Cell n → Fin d) : sampleSize x ≤ n^2 := by
  simpa [sampleSize,Cell,Fintype.card_prod,pow_two] using
    card_le_univ (univ.filter fun p => x p = 0)

end XYSort.RAM.Label
end

-- Solutions.EndpointSetup
section
namespace XYSort.RAM.Endpt
variable {n : ℕ} (P : Program)
theorem space (hn : 4 ≤ n) (hf : 15 ≤ P.factor) :
    1+53*n^2 < radix P n ∧ n^2+3*(Lpar n)^2 < radix P n := by
  have he : ell n ≤ 2*n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have h₁ : n^2 ≤ n^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₂ : (Lpar n)^2 ≤ 16*n^4 := by
    unfold Lpar
    rw [← pow_mul]
    exact (Nat.pow_le_pow_left he 4).trans_eq (by ring)
  have h₃ : 64*n^4 ≤ n^7 :=
    (Nat.mul_le_mul_right _ (show 64 ≤ n^3 from Nat.pow_le_pow_left hn 3)).trans_eq
      (pow_add n 3 4).symm
  have sq : 16 ≤ n^2 := Nat.pow_le_pow_left hn 2
  have cap := radix_power_lt P n (a := 7) (by omega)
  omega

variable (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
private theorem layout_correct (hn : 4 ≤ n) (hf : 15 ≤ P.factor)
    (h0 : s.reg 0 = n) (h5 : s.reg 5 = ell n) :
    ∃ z, Exec P X Y tape (straight layout) s 14 z ∧ z.mem = s.mem ∧
      z.reg 0 = n ∧ z.reg 1 = 1 ∧ z.reg 2 = 1+37*n^2 ∧ z.reg 3 = 53*n^2 ∧
      z.reg 4 = 1+5*n^2 ∧ z.reg 5 = 3*(Lpar n)^2 ∧ z.reg 32 = s.reg 32 := by
  obtain ⟨cap,bound⟩ := space P hn hf
  have sq : 16 ≤ n^2 := Nat.pow_le_pow_left hn 2
  have c1 : 1 < radix P n := by omega
  have c3 : 3 < radix P n := by omega
  have c5 : 5 < radix P n := by omega
  have c37 : 37 < radix P n := by omega
  have c53 : 53 < radix P n := by omega
  have n2 : n^2 < radix P n := by omega
  have m5 : 5*n^2 < radix P n := by omega
  have m37 : 37*n^2 < radix P n := by omega
  have m53 : 53*n^2 < radix P n := by omega
  have a5 : 1+5*n^2 < radix P n := by omega
  have a37 : 1+37*n^2 < radix P n := by omega
  have ep : 0 < ell n := Nat.clog_pos (by decide) (by omega : 1 < 2*n)
  have le : Lpar n ≤ (Lpar n)^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos ep)
  have m1 : Lpar n < radix P n := by omega
  have m2 : (Lpar n)^2 < radix P n := by omega
  have m3 : 3*(Lpar n)^2 < radix P n := by omega
  unfold Lpar at m1 m2 m3 ⊢
  refine ⟨_,straight_exec P X Y layout tape s,rfl,h0,?_⟩
  simp (config := {decide := true}) only [layout,calculate,Prim.eval,Data.write,Op.eval,
    if_false,if_true,h0,h5,← pow_two,Nat.mod_eq_of_lt c1,Nat.mod_eq_of_lt c3,
    Nat.mod_eq_of_lt c5,Nat.mod_eq_of_lt c37,Nat.mod_eq_of_lt c53,Nat.mod_eq_of_lt n2,
    Nat.mod_eq_of_lt m5,Nat.mod_eq_of_lt m37,Nat.mod_eq_of_lt m53,Nat.mod_eq_of_lt a5,
    Nat.mod_eq_of_lt a37,Nat.mod_eq_of_lt m1,Nat.mod_eq_of_lt m2,Nat.mod_eq_of_lt m3,and_self]

theorem setup_correct (hn : 4 ≤ n) (hf : 15 ≤ P.factor) (h0 : s.reg 0 = n) :
    ∃ t ≤ 100*n^2, ∃ z, Exec P X Y tape setup s t z ∧ z.mem = s.mem ∧
      z.reg 0 = n ∧ z.reg 1 = 1 ∧ z.reg 2 = 1+37*n^2 ∧ z.reg 3 = 53*n^2 ∧
      z.reg 4 = 1+5*n^2 ∧ z.reg 5 = 3*(Lpar n)^2 ∧ z.reg 32 = s.reg 32 := by
  have cap := (space P hn hf).1
  have sq : 16 ≤ n^2 := Nat.pow_le_pow_left hn 2
  have grow : n ≤ n^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)
  have one : 1 < radix P n := by omega
  have arg : n+n < radix P n := by omega
  have fit : 2^(Nat.clog 2 (2*n))+1 < radix P n := by
    have h : 1 < 2*n := by omega
    have hp := Nat.clog_pos (by decide : 1 < 2) h
    have pre := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h
    have eq : 2^(Nat.clog 2 (2*n)) = 2^(Nat.clog 2 (2*n)).pred*2 := by
      rw [← pow_succ]
      exact congrArg (fun i => 2^i) (Nat.succ_pred_eq_of_pos hp).symm
    omega
  let r := calculate P X Y tape s scaleInit
  have r1 : r.reg 1 = 2*n := by
    simp [r,scaleInit,calculate,Prim.eval,Data.write,Op.eval,h0,Nat.mod_eq_of_lt arg,two_mul]
  have r3 : r.reg 3 = 1 := Nat.mod_eq_of_lt one
  obtain ⟨u,log,hu,keep,mem⟩ := exec_logSetup P X Y (dropTape tape 2) r r1 r3 fit
  obtain ⟨z,last,zm,z0,z1,z2,z3,z4,z5,z32⟩ :=
    layout_correct P X Y (dropTape (dropTape tape 2) (logTime (2*n))) u hn hf
      ((keep 0 (by decide) (by decide)).trans h0) hu
  refine ⟨2+(logTime (2*n)+14),?_,z,
    .seq (straight_exec P X Y scaleInit tape s) (.seq log last),zm.trans mem,z0,z1,z2,z3,z4,z5,
    z32.trans (keep 32 (by decide) (by decide))⟩
  have le : Nat.clog 2 (2*n) ≤ 2*n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  unfold logTime
  omega

end XYSort.RAM.Endpt
end

-- Solutions.EndpointStep
section
namespace XYSort.RAM.Endpt
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
private theorem read_correct {a k g : ℕ}
    (hk : g+k+1 < radix P n) (h1 : s.reg 1 = 1) (h2 : s.reg 2 = a)
    (h5 : s.reg 5 = k) (hg : s.mem a = g) :
    ∃ v, Exec P X Y tape (straight readGuess) s 3 v ∧ v.mem = s.mem ∧
      (∀ j, j < 6 ∨ 8 < j → v.reg j = s.reg j) ∧
      v.reg 6 = g ∧ v.reg 7 = g+k ∧ v.reg 8 = k+1 := by
  have fg : g < radix P n := by omega
  have fk : k+1 < radix P n := by omega
  have fsum : g+k < radix P n := by omega
  refine ⟨_, straight_exec P X Y readGuess tape s,rfl,?_,?_⟩
  · intro j hj
    simp only [readGuess,calculate,Prim.eval,Data.write,show j ≠ 6 by omega,
      show j ≠ 7 by omega,show j ≠ 8 by omega,if_false]
  · simp (config := {decide := true}) only [readGuess,calculate,Prim.eval,Data.write,
      Op.eval,if_false,if_true,h1,h2,h5,hg,Nat.mod_eq_of_lt fg,Nat.mod_eq_of_lt fk,
      Nat.mod_eq_of_lt fsum,and_self]

private theorem lower_correct {k g : ℕ} (hk : g+k+1 < radix P n)
    (h6 : s.reg 6 = g) (h8 : s.reg 8 = k+1) :
    ∃ t ≤ 3, ∃ v, Exec P X Y tape lowerEndpoint s t v ∧ v.mem = s.mem ∧
      (∀ j, j ≠ 8 → v.reg j = s.reg j) ∧ v.reg 8 = g-k-1 := by
  by_cases h : s.reg 8 ≤ s.reg 6
  · refine ⟨2,by decide, s.write (radix P n) 8 (s.reg 6+radix P n-s.reg 8),
      .ifTrue h (.prim _),rfl,fun _ hj => if_neg hj,?_⟩
    change (s.reg 6+radix P n-s.reg 8) % radix P n = _
    rw [show s.reg 6+radix P n-s.reg 8 = radix P n+(g-k-1) by omega,
      Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
  · refine ⟨3,le_rfl,s.write (radix P n) 8 0,.ifFalse h (.prim _),rfl,fun _ hj => if_neg hj,?_⟩
    change 0 % radix P n = _
    rw [Nat.zero_mod]
    omega

private theorem store_correct {b lo hi : ℕ}
    (hb : b+2 < radix P n) (h1 : s.reg 1 = 1) (h4 : s.reg 4 = b)
    (h8 : s.reg 8 = lo) (h7 : s.reg 7 = hi) :
    ∃ v, Exec P X Y tape (straight storePair) s 4 v ∧ (∀ j, j ≠ 4 → v.reg j = s.reg j) ∧
      v.reg 4 = b+2 ∧ ∀ i, v.mem i = if i = b+1 then hi else if i = b then lo else s.mem i := by
  have h : b+1 < radix P n := by omega
  refine ⟨_,straight_exec P X Y storePair tape s,?_,?_,?_⟩
  · intro j hj
    simp only [storePair,calculate,Prim.eval,Data.write,Data.store,hj,if_false]
  · change ((s.reg 4+s.reg 1) % radix P n + s.reg 1) % radix P n = _
    rw [h4,h1,Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt hb]
  · intro i
    simp only [storePair,calculate,Prim.eval,Data.write,Data.store,
      show (7:ℕ) ≠ 4 by decide,if_false,if_true,Op.eval,h4,h1,h7,h8,Nat.mod_eq_of_lt h]

theorem step_correct (a b k g : ℕ) (_ha : a < radix P n) (hb : b+2 < radix P n)
    (hk : g+k+1 < radix P n) (h1 : s.reg 1 = 1) (h2 : s.reg 2 = a)
    (h4 : s.reg 4 = b) (h5 : s.reg 5 = k) (hg : s.mem a = g) :
    ∃ t ≤ 20, ∃ z, Exec P X Y tape stepCmd s t z ∧
      (∀ j, j < 4 ∨ j = 5 ∨ 10 < j → z.reg j = s.reg j) ∧
      z.reg 4 = b+2 ∧ z.mem b = g-k-1 ∧ z.mem (b+1) = g+k ∧
      ∀ i, i < b ∨ b+2 ≤ i → z.mem i = s.mem i := by
  obtain ⟨v,read,vm,vr,v6,v7,v8⟩ := read_correct P X Y tape s hk h1 h2 h5 hg
  obtain ⟨t,cost,w,lower,wm,wr,w8⟩ := lower_correct P X Y (dropTape tape 3) v hk v6 v8
  obtain ⟨z,store,zr,z4,mem⟩ := store_correct P X Y (dropTape (dropTape tape 3) t) w hb
    ((wr 1 (by decide)).trans ((vr 1 (by decide)).trans h1))
    ((wr 4 (by decide)).trans ((vr 4 (by decide)).trans h4)) w8 ((wr 7 (by decide)).trans v7)
  refine ⟨3+(t+4),by omega,z,.seq read (.seq lower store),?_,z4,?_,?_,?_⟩
  · intro j hj
    rw [zr j (by omega),wr j (by omega),vr j (by omega)]
  · rw [mem,if_neg (by omega),if_pos rfl]
  · rw [mem,if_pos rfl]
  · intro i hi
    rw [mem,if_neg (by omega),if_neg (by omega),wm,vm]

end XYSort.RAM.Endpt
end

-- Solutions.EndpointLoop
section
namespace XYSort.RAM.Endpt
theorem expand_correct {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (a b k m : ℕ) (g : ℕ → ℕ)
    (hp : 0 < m) (ha : a+m < radix P n) (hb : b+2*m ≤ a)
    (hk : ∀ i < m, g i + k + 1 < radix P n) (h1 : s.reg 1 = 1)
    (h2 : s.reg 2 = a) (h3 : s.reg 3 = a+m-1) (h4 : s.reg 4 = b)
    (h5 : s.reg 5 = k) (hg : ∀ i < m, s.mem (a+i) = g i) :
    ∃ t ≤ 30*m, ∃ z, Exec P X Y tape expand s t z ∧ z.reg 0 = s.reg 0 ∧
      z.reg 32 = s.reg 32 ∧ (∀ i < b, z.mem i = s.mem i) ∧
      ∀ i < m, z.mem (b+2*i) = g i-k-1 ∧ z.mem (b+2*i+1) = g i+k := by
  let I (i : ℕ) (u : Data) := u.reg 0 = s.reg 0 ∧ u.reg 32 = s.reg 32 ∧
    u.reg 4 = b+2*i ∧ u.reg 5 = k ∧
    (∀ j, j < b ∨ b+2*i ≤ j → u.mem j = s.mem j) ∧
    ∀ j < i, u.mem (b+2*j) = g j-k-1 ∧ u.mem (b+2*j+1) = g j+k
  have init : I 0 s := ⟨rfl,rfl,by simpa using h4,h5,fun _ _ => rfl,
    fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  have step (i : ℕ) (hi : i < m) (u : Data) (w : ℕ → Fin (radix P n))
      (u2 : u.reg 2 = a+i) (u3 : u.reg 3 = a+m-1) (u1 : u.reg 1 = 1) (inv : I i u) :
      ∃ t z, Exec P X Y w stepCmd u t z ∧ 0 ≤ t ∧ t ≤ 20 ∧
        z.reg 2 = a+i ∧ z.reg 3 = a+m-1 ∧ z.reg 1 = 1 ∧
        I (i+1) (z.write (radix P n) 2 (a+i+1)) := by
    obtain ⟨u0,u32,u4,u5,frame,prev⟩ := inv
    have read : u.mem (a+i) = g i := (frame _ (by omega)).trans (hg i hi)
    obtain ⟨t,ht,z,run,keep,z4,lo,hi',away⟩ :=
      step_correct P X Y w u (a+i) (b+2*i) k (g i)
        (by omega) (by omega) (hk i hi) u1 u2 u4 u5 read
    refine ⟨t,z,run,Nat.zero_le _,ht,
      (keep 2 (by decide)).trans u2,(keep 3 (by decide)).trans u3,
      (keep 1 (by decide)).trans u1,(keep 0 (by decide)).trans u0,
      (keep 32 (by decide)).trans u32,?_,(keep 5 (by decide)).trans u5,?_,?_⟩
    · change z.reg 4 = _
      omega
    · intro j hj
      change z.mem j = _
      exact (away j (by omega)).trans (frame j (by omega))
    · intro j hj
      change z.mem (b+2*j) = _ ∧ z.mem (b+2*j+1) = _
      by_cases eq : j = i
      · subst j
        exact ⟨lo,hi'⟩
      rw [away _ (by omega),away _ (by omega)]
      exact prev j (by omega)
  obtain ⟨t,z,run,_,bound,_,_,_,z0,z32,_,_,frame,labels⟩ :=
    exec_range_bounds P X Y tape s stepCmd I (fun _ => 0) (fun _ => 20)
      (cur := 2) (last := 3) (one := 1) (base := a) (m := m)
      (by decide) (by decide) (by omega) ha h2 h3 h1 init step
  rw [rangeCost_const] at bound
  exact ⟨t,by omega,z,run,z0,z32,fun i hi => frame i (.inl hi),labels⟩

end XYSort.RAM.Endpt
end

-- Solutions.RankExpand
section
namespace XYSort.RAM.Endpt
open Locate Finset
variable {n : ℕ}
set_option maxHeartbeats 800000 in
theorem generate_correct (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (hn : 4 ≤ n) (hf : 15 ≤ P.factor) (h : RankData X Y s) :
    ∃ t ≤ 600*budget n, ∃ z, Exec P X Y tape generate s t z ∧ Prepared P X Y z := by
  obtain ⟨d,inst,x,E,g,h0,h32,samp,mem,fit,small,hit,gaps⟩ := h
  obtain ⟨cap,wide⟩ := space P hn hf
  have sq : 0 < n^2 := by positivity
  let b := 1+5*n^2
  let k := 3*(Lpar n)^2
  have hk (i : ℕ) (hi : i < 16*n^2) : g i + k + 1 < radix P n := by
    have := fit i hi
    unfold k; omega
  obtain ⟨i,ic,u,init,same,u0,u1,u2,u3,u4,u5,u32⟩ :=
    Endpt.setup_correct P X Y tape s hn hf h0
  obtain ⟨j,jc,z,loop,z0,z32,fr,out⟩ :=
    expand_correct P X Y (dropTape tape i) u (1+37*n^2) b k (16*n^2) g
      (by omega) (by omega) (by unfold b; omega) hk u1 u2 (by omega) u4 u5
      (by intro l hl; rw [same,mem _ hl])
  let vals (p : Cell n) (l : Fin 32) := z.mem (b+32*(indexCell n p).val+l.val)
  let js (p : Cell n) := List.ofFn (vals p)
  have pairs (p : Cell n) (l : ℕ) (hl : l < 16) :
      let v := g (16*(indexCell n p).val+l)
      vals p ⟨2*l,by omega⟩ = v-k-1 ∧ vals p ⟨2*l+1,by omega⟩ = v+k := by
    have low := (indexCell n p).isLt
    dsimp only [vals]
    rw [show b + 32*(indexCell n p).val + 2*l = b+2*(16*(indexCell n p).val+l) by omega,
      show b + 32*(indexCell n p).val + (2*l+1) = b+2*(16*(indexCell n p).val+l)+1 by omega]
    exact out _ (by omega)
  refine ⟨i+j,?_,z,.seq init loop,d,inst,x,E,js,z0.trans u0,z32.trans (u32.trans h32),
    ?_,?_,fun _ => List.length_ofFn,?_,small,?_,gaps⟩
  · have big : n^2 ≤ budget n := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  · intro l
    have le := Label.sample_size_bound x
    have low := l.isLt
    rw [fr _ (by unfold b; omega),same,samp]
  · intro p l hl
    simp only [js,List.getElem_ofFn]; rfl
  · intro p v hv
    obtain ⟨l,rfl⟩ := List.mem_ofFn.mp hv
    have low := (indexCell n p).isLt
    have h := hk (16*(indexCell n p).val+l.val/2) (by omega)
    obtain ⟨a,c⟩ := pairs p (l.val/2) (by omega)
    by_cases even : l.val = 2*(l.val/2)
    · rw [show l = (⟨2*(l.val/2),by omega⟩ : Fin 32) from Fin.ext even,a]
      omega
    · rw [show l = (⟨2*(l.val/2)+1,by omega⟩ : Fin 32) from Fin.ext (by dsimp; omega),c]
      omega
  · intro p hp
    obtain ⟨l,hl,left,right⟩ := hit p hp
    obtain ⟨a,c⟩ := pairs p l hl
    unfold k at a c
    refine ⟨?_,_,List.mem_ofFn.mpr ⟨_,c⟩,right,by omega⟩
    by_cases low : sampleRank x (trueRank X Y) p ≤ 6*(Lpar n)^2
    · exact .inl low
    · exact .inr ⟨_,List.mem_ofFn.mpr ⟨_,a⟩,by omega,by omega⟩

theorem generate_safe : ClockSafe generate := by unfold ClockSafe; decide +kernel

theorem generate_det : ClockDeterministic generate := by unfold ClockDeterministic; decide +kernel

end XYSort.RAM.Endpt
end

-- Solutions.AdaptiveTail
section
namespace XYSort.RAM
open Finset
/-- The second test's starting time, duration and bad set may all depend
on the initial tape prefix. Its window must start after that prefix. -/
theorem adaptive_tail (P : Program) (n m L : ℕ) (A : Finset (Words P n m)) (ε : ℝ)
    (hp : 0 ≤ ε) (Q : (ℕ → Fin (radix P n)) → Prop)
    (ok : ∀ w ∉ A, ∃ (i v : ℕ) (B : Finset (Words P n v)), m ≤ i ∧ i+v ≤ L ∧
      (B.card:ℝ) / Fintype.card (Words P n v) ≤ ε ∧
      ∀ tape, tapeSlice P n 0 m tape = w → tapeSlice P n i v tape ∉ B → Q tape) :
    ∃ D : Finset (Words P n (m+L)),
      (D.card:ℝ) / Fintype.card (Words P n (m+L)) ≤
        (A.card:ℝ)/Fintype.card (Words P n m) + ε ∧
      ∀ tape, tapeSlice P n 0 (m+L) tape ∉ D → Q tape := by
  classical
  have pos (t : ℕ) : (0:ℝ) < Fintype.card (Words P n t) := by
    have : Nonempty (Words P n t) := ⟨fun _ => ⟨0,radix_pos P n⟩⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  let N : ℝ := Fintype.card (Words P n L)
  have fiber (w : Words P n m) : ∃ F : Finset (Words P n L),
      (F.card:ℝ) ≤ (if w ∈ A then N else 0) + ε*N ∧
      ∀ tape, tapeSlice P n 0 m tape = w → tapeSlice P n m L tape ∉ F → Q tape := by
    by_cases hw : w ∈ A
    · refine ⟨univ,?_,fun _ _ ht => (ht (mem_univ _)).elim⟩
      rw [card_univ,if_pos hw]
      exact le_add_of_nonneg_right (mul_nonneg hp (pos L).le)
    obtain ⟨i,v,B,hmi,hL,hB,good⟩ := ok w hw
    let slot : Fin v → Fin L := fun j => ⟨i-m+j.val,by omega⟩
    have inj : Function.Injective slot := by
      intro j k he
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))
    refine ⟨univ.filter (fun y : Words P n L => y ∘ slot ∈ B),?_,?_⟩
    · rw [if_neg hw,zero_add]
      exact (div_le_iff₀ (pos L)).mp ((slots_fraction (radix_pos P n) slot inj B).trans_le hB)
    · intro tape pref htail
      apply good tape pref
      intro bad
      apply htail
      have win : tapeSlice P n m L tape ∘ slot = tapeSlice P n i v tape := by
        funext j
        change tape (m+(i-m+j.val)) = tape (i+j.val)
        congr 1
        omega
      exact mem_filter.mpr ⟨mem_univ _,by rwa [win]⟩
  choose F bound good using fiber
  let e := Fin.appendEquiv (α := Fin (radix P n)) m L
  let D := univ.filter fun w : Words P n (m+L) => (e.symm w).2 ∈ F (e.symm w).1
  refine ⟨D,?_,?_⟩
  · have count : D.card = ∑ w, (F w).card := by
      unfold D
      rw [card_filter,← Equiv.sum_comp e,Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply,← card_filter]
      simp
    rw [count,Nat.cast_sum]
    apply (div_le_iff₀ (pos (m+L))).mpr
    refine (sum_le_sum fun w _ => bound w).trans ?_
    rw [sum_add_distrib,← sum_filter,show (univ.filter (fun w => w ∈ A)) = A by ext; simp,
      sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,Fintype.card_congr e.symm,
      Fintype.card_prod,Nat.cast_mul,add_mul,← mul_assoc (_/_),div_mul_cancel₀ _ (pos m).ne']
    unfold N
    rw [mul_left_comm ε]
  · intro tape ht
    apply good (tapeSlice P n 0 m tape) tape rfl
    intro bad
    apply ht
    have suf : (e.symm (tapeSlice P n 0 (m+L) tape)).2 = tapeSlice P n m L tape := by
      funext j
      change tape (0+(m+j.val)) = tape (m+j.val)
      rw [Nat.zero_add]
    exact mem_filter.mpr ⟨mem_univ _,by rw [suf]; exact bad⟩

end XYSort.RAM
end

-- Solutions.GuessTarget
section
namespace XYSort.RAM.Endpt
open Finset Filter
/-- An implementation target ending at 16 guesses per cell. The
remainder of Section 6.5 is implemented on the actual machine. -/
def MakesGuesses (cmd : Cmd) (C f e k : ℕ) : Prop :=
  ClockSafe cmd ∧ 0 < C ∧ 15 ≤ f ∧ Even (f+1) ∧ 100*C < 2^(f-5) ∧
  let P := completeProgram f C (.seq cmd generate)
  ∀ᶠ n : ℕ in atTop, ∃ L : ℕ, ∀ X Y : Fin n → ℝ, ∀ s : Data,
    Analyzed X Y k s → (∀ i, s.mem i < radix P n) →
    ∃ v ≤ L, ∃ B : Finset (Words P n v),
      (B.card:ℝ) / Fintype.card (Words P n v) ≤ (e:ℝ)/(n:ℝ)^5 ∧
      ∀ (w : ℕ → Fin (radix P n)), tapeSlice P n 0 v w ∉ B →
      ∀ a : Data, a.mem = s.mem → a.reg 0 = n → a.reg 32 = sampleLength n → a.reg 33 = scales n →
      a.reg 40 = n → a.reg 41 = C*budget n → a.reg 42 = 1 → a.reg 41+1 < radix P n → Launched P X Y s a C →
      ∃ t z, Exec P X Y w (clockCore cmd) a t z ∧
        111600*budget n ≤ z.reg 41 ∧ RankData X Y z

private theorem keep_prepared {n : ℕ} {P : Program} {X Y : Fin n → ℝ} {s z : Data}
    (hs : Locate.Prepared P X Y s) (a : ClockAgree s z) : Locate.Prepared P X Y z := by
  obtain ⟨d,inst,x,E,js,h0,h32,sample,mem,rest⟩ := hs
  refine ⟨d,inst,x,E,js,(a.reg 0 rfl).trans h0,(a.reg 32 rfl).trans h32,?_,?_,rest⟩
  · intro i; rw [a.mem,sample]
  · intro p i hi; rw [a.mem,mem p i hi]

private theorem clock_post {n t : ℕ} (P : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix P n))
    {s z : Data} {cmd : Cmd} (safe : ClockSafe cmd)
    (one : s.reg 42 = 1) (cap : s.reg 41+1 < radix P n)
    (run : Exec P X Y w (clockCore cmd) s t z) :
    z.reg 42 = 1 ∧ z.reg 41+1 < radix P n := by
  let tape : ℕ → Fin (radix P n) := fun i => w (i-1)
  have same : s.write (radix P n) 42 1 = s := by
    have he : (fun j => if j = 42 then 1 % radix P n else s.reg j) = s.reg := by
      funext j
      split
      · subst j; rw [Nat.mod_eq_of_lt (by omega),one]
      · rfl
    exact congrArg (fun r => Data.mk r s.mem) he
  have init : Exec P X Y tape (.const 42 1) s 1 s := by
    simpa only [same] using
      (show Exec P X Y tape (.const 42 1) s 1 (s.write (radix P n) 42 1) from .prim _)
  have tail : dropTape tape 1 = w := by
    funext i; dsimp only [dropTape,tape]; congr 1; omega
  have ex : Exec P X Y tape (clock cmd) s (1+t) z :=
    .seq init (by rw [tail]; exact run)
  obtain ⟨_,r,clocked,_,le,r42,_⟩ := exec_clock_full P X Y tape s cmd safe cap
  obtain rfl := (ex.unique clocked).2
  exact ⟨r42,by omega⟩

theorem MakesGuesses.to_probes {cmd : Cmd} {C f e k : ℕ} (impl : MakesGuesses cmd C f e k) :
    MakesProbes (.seq cmd generate) C f e k := by
  obtain ⟨safe,hc,hf,he,hC,mid⟩ := impl
  refine ⟨(Bool.and_eq_true _ _).mpr ⟨safe,generate_safe⟩,hc,hf,he,hC,?_⟩
  intro P
  filter_upwards [mid,eventually_ge_atTop 4] with n h hn
  obtain ⟨L,h⟩ := h
  refine ⟨L,?_⟩
  intro X Y s analysis fits
  obtain ⟨v,hv,B,prob,ok⟩ := h X Y s analysis fits
  refine ⟨v,hv,B,prob,?_⟩
  intro w hw a am a0 a32 a33 a40 a41 a42 cap start
  obtain ⟨i,u,run,fuel,rank⟩ := ok w hw a am a0 a32 a33 a40 a41 a42 cap start
  obtain ⟨u42,space⟩ := clock_post P X Y w safe a42 cap run
  obtain ⟨j,cost,z,g,ready⟩ := generate_correct P X Y w u hn hf rank
  obtain ⟨l,r,ex,agree,_,_,_,low⟩ :=
    g.clock_core_sim generate_safe generate_det (.refl _) u42 (by omega) space (dropTape w i)
  exact ⟨i+l,r,.seq run ex,by omega,keep_prepared ready agree⟩

theorem main_of_guesses (impl : ∃ cmd C f e k, MakesGuesses cmd C f e k) :
    ∃ P : Program, lasVegas P ∧
      ∃ C n₀ : ℕ, 0 < C ∧ 2 ≤ n₀ ∧
        ∀ n ≥ n₀, ∀ X Y : Fin n → ℝ,
          meanAtMost P X Y (C * budget n) ∧
          tailProb P X Y (C * budget n) * (n : ℝ)^5 ≤ (C : ℝ) := by
  obtain ⟨cmd,C,f,e,k,h⟩ := impl
  exact main_of_probes ⟨_,_,_,_,_,h.to_probes⟩

end XYSort.RAM.Endpt
end

-- Solutions.IndexedTarget
section
namespace XYSort.RAM.Endpt
open Finset Filter
variable {n d : ℕ} [NeZero d]
theorem Model.length_nat {X Y : Fin n → ℝ} {x : Cell n → Fin d} {A B : Fin n → ℤ}
    (h : Model X Y x A B) (p : Cell n) :
    WT.sums (toListNat A) (toListNat B) p < 2^modelBits n := by
  have u := (h.pos p.1).1
  have v := (h.pos p.2).2
  have w := h.length p
  unfold intVals val at w
  unfold WT.sums toListNat
  omega

theorem index_below {n a : ℕ} (hn : 120000000 ≤ n) (ha : a ≤ n^5) :
    WT.nextFree n a ≤ n^6 := by
  have h : 3000000000*n^2 ≤ n^5 := by
    rw [show 5=3+2 by decide,Nat.pow_add]
    exact Nat.mul_le_mul_right _ ((by decide : 3000000000≤2000^3).trans (Nat.pow_le_pow_left (by omega : 2000≤n) 3))
  have v : 2*n^5 ≤ n^6 := by rw [pow_succ' n 5]; exact Nat.mul_le_mul_right _ (by omega)
  have := WT.dual_space (a:=a) hn
  omega

private theorem add_failure (hn : 4 ≤ n) (e : ℕ) :
    (e:ℝ)/(n:ℝ)^5 + (1/(n:ℝ)^8+1/(n:ℝ)^8) ≤ ((e+2:ℕ):ℝ)/(n:ℝ)^5 := by
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  push_cast
  rw [← add_div,one_add_one_eq_two,add_div (e:ℝ)]
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_right₀ h (by decide)))

set_option maxHeartbeats 1300000 in
theorem indexed_makes_guesses {solver seek : Cmd} {C f e k c : ℕ}
    (m : WritesModel solver seek C f e k c) (r : RanksFromIndex seek c) :
    MakesGuesses (indexed solver seek) C f (e+2) k := by
  obtain ⟨safe,hC,hf,he,hu,make⟩ := m
  obtain ⟨ss,sd,search⟩ := r
  have both : ClockSafe (indexed solver seek) :=
    Bool.and_eq_true_iff.mpr ⟨safe,Bool.and_eq_true_iff.mpr ⟨WT.build_safe,ss⟩⟩
  refine ⟨both,hC,by omega,he,hu,?_⟩
  intro P
  have fac : 70≤P.factor := hf
  filter_upwards [make,WT.build_correct,search,eventually_ge_atTop 120000000] with n hm hb hs hn
  obtain ⟨L,ok⟩ := hm
  refine ⟨L+(L+500*n),?_⟩
  intro X Y s analysis fits
  obtain ⟨v,hv,bad,prob,step⟩ := ok X Y s analysis fits
  let Q := fun w : ℕ → Fin (radix P n) => ∀ a : Data, StartModel P s a n C → Launched P X Y s a C →
    ∃ t z, Exec P X Y w (clockCore (indexed solver seek)) a t z ∧
        111600*budget n ≤ z.reg 41 ∧ RankData X Y z
  have join : ∃ D : Finset (Words P n (v+(L+500*n))),
      (D.card:ℝ) / Fintype.card (Words P n (v+(L+500*n))) ≤
        (bad.card:ℝ)/Fintype.card (Words P n v)+(1/(n:ℝ)^8+1/(n:ℝ)^8) ∧
        ∀ tape, tapeSlice P n 0 (v+(L+500*n)) tape ∉ D → Q tape := by
    apply adaptive_tail P n v (L+500*n) bad _ (by positivity) Q
    intro w hw
    obtain ⟨t,ht,lo,d,inst,x,A,B,model,run⟩ := step w hw
    obtain ⟨E,pr,build⟩ := hb P fac _ _ model.length_nat
    refine ⟨t,500*n,E,lo,by omega,pr,?_⟩
    intro tape early fresh init hi start
    obtain ⟨y,ey,l,a,sample,hl,la,ha,base,r50,r43,src,one,fuel,space,high⟩ := run tape early init hi start
    change y.reg 41+1 < radix P n at space
    have window : tapeSlice P n 0 (500*n) (dropTape tape t) = tapeSlice P n t (500*n) tape := by
      funext j; simp only [dropTape,tapeSlice,Nat.zero_add]
    obtain ⟨u,z,q,ez,fz,_,z42,z41,gas,ready⟩ := build X Y (dropTape tape t)
      (by rw [window]; exact fresh) y l a (by omega) la ha base r50 r43 src one (by omega) space
    have samp : Locate.Sample X Y x z (1+4*n^2) := by
      intro i
      have len := Label.sample_size_bound x
      have ii := i.isLt
      rw [fz _ (Or.inl (by omega)),sample]
    have zero : Blank n z := by
      intro i hi
      have := index_below hn ha
      have := Nat.pow_le_pow_right (by omega : 0<n) (show 5≤6 by decide)
      rw [fz _ (Or.inr (by omega)),high i hi]
    have counts := Trie.value_costs (by omega) x (trueRank X Y) A B model.length model.guess
    obtain ⟨p,hp,dst,read,rank⟩ := hs P fac X Y x A B model counts tape z a q
      ha (by omega) zero samp ready
    rw [Nat.add_mul] at fuel
    obtain ⟨i,out,eo,agree,_,_,_,cost⟩ := read.clock_core_sim ss sd (.refl _) z42
      (by omega) (by omega) (dropTape (dropTape tape t) u)
    refine ⟨t+(u+i),out,.seq ey (.seq ez eo),by omega,?_⟩
    obtain ⟨d',nd',x',E',g,h0,h32,sm,vals,bds,ex,near,small⟩ := rank
    refine ⟨d',nd',x',E',g,(agree.reg 0 rfl).trans h0,(agree.reg 32 rfl).trans h32,
      ?_,?_,bds,ex,near,small⟩
    · intro j; rw [agree.mem,sm]
    · intro j hj; rw [agree.mem,vals j hj]
  obtain ⟨D,hD,done⟩ := join
  refine ⟨v+(L+500*n),by omega,D,(hD.trans (add_le_add_left prob _)).trans (add_failure (by omega) e),?_⟩
  intro w hw a am a0 a32 a33 a40 a41 a42 fit
  exact done w hw a ⟨am,a0,a32,a33,a40,a41,a42,fit⟩



end XYSort.RAM.Endpt
end

section
open XYSort XYSort.RAM XYSort.RAM.Endpt
open Finset Filter
variable {n d : ℕ} [NeZero d]
theorem solution (impl : ∃ solver seek C f e k c,
    WritesModel solver seek C f e k c ∧ RanksFromIndex seek c) :
    ∃ P : Program, lasVegas P ∧
      ∃ C n₀ : ℕ, 0 < C ∧ 2 ≤ n₀ ∧
        ∀ n ≥ n₀, ∀ X Y : Fin n → ℝ,
          meanAtMost P X Y (C * budget n) ∧
          tailProb P X Y (C * budget n) * (n : ℝ)^5 ≤ (C : ℝ) := by
  obtain ⟨solver,seek,C,f,e,k,c,h,g⟩ := impl
  exact main_of_guesses ⟨_,_,_,_,_,indexed_makes_guesses h g⟩
end
