-- Prove2me | solution 1 for BoundInfo.eq_H_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:31:19.413694+00:00
-- url     : https://prove2.me/submissions/e4d8c355-51f9-4f70-ac1b-4fedcd3ba543

import Mathlib
import Definitions.hex_94.hex_d0.Def_BoundInfo_InfoTheory
import Definitions.hex_c8.hex_57.Def_BoundInfo_RennerWolf

set_option autoImplicit false

open Classical

open BoundInfo

namespace A4F1

open Real

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The (unnormalized) mutual information of a nonnegative matrix, in nats. -/
noncomputable def gm (N : X × Y → ℝ) : ℝ :=
  ∑ x, negMulLog (∑ y, N (x, y)) + ∑ y, negMulLog (∑ x, N (x, y)) - ∑ p, negMulLog (N p) -
    negMulLog (∑ p, N p)

/-- The product law `r(x) c(y) / T`. -/
noncomputable def qm (N : X × Y → ℝ) (p : X × Y) : ℝ :=
  (∑ y, N (p.1, y)) * (∑ x, N (x, p.2)) / ∑ q, N q

lemma row_le (N : X × Y → ℝ) (hN : ∀ p, 0 ≤ N p) (p : X × Y) : N p ≤ ∑ y, N (p.1, y) :=
  Finset.single_le_sum (f := fun y => N (p.1, y)) (fun y _ => hN _) (Finset.mem_univ p.2)

lemma col_le (N : X × Y → ℝ) (hN : ∀ p, 0 ≤ N p) (p : X × Y) : N p ≤ ∑ x, N (x, p.2) :=
  Finset.single_le_sum (f := fun x => N (x, p.2)) (fun x _ => hN _) (Finset.mem_univ p.1)

lemma tot_le (N : X × Y → ℝ) (hN : ∀ p, 0 ≤ N p) (p : X × Y) : N p ≤ ∑ q, N q :=
  Finset.single_le_sum (fun q _ => hN q) (Finset.mem_univ p)

lemma sum_rows (N : X × Y → ℝ) : ∑ x, ∑ y, N (x, y) = ∑ q, N q := by
  rw [Fintype.sum_prod_type]

lemma sum_cols (N : X × Y → ℝ) : ∑ y, ∑ x, N (x, y) = ∑ q, N q := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]

lemma qm_nonneg (N : X × Y → ℝ) (hN : ∀ p, 0 ≤ N p) (p : X × Y) : 0 ≤ qm N p := by
  unfold qm
  apply div_nonneg (mul_nonneg (Finset.sum_nonneg (fun _ _ => hN _))
    (Finset.sum_nonneg (fun _ _ => hN _))) (Finset.sum_nonneg (fun _ _ => hN _))

lemma qm_pos (N : X × Y → ℝ) (hN : ∀ p, 0 ≤ N p) (p : X × Y) (hp : 0 < N p) : 0 < qm N p := by
  unfold qm
  have h1 := lt_of_lt_of_le hp (row_le N hN p)
  have h2 := lt_of_lt_of_le hp (col_le N hN p)
  have h3 := lt_of_lt_of_le hp (tot_le N hN p)
  positivity

lemma sum_qm (N : X × Y → ℝ) (hN : ∀ p, 0 ≤ N p) : ∑ p, qm N p = ∑ q, N q := by
  unfold qm
  rw [← Finset.sum_div, Fintype.sum_prod_type]
  simp only
  rw [← Finset.sum_mul_sum, sum_rows, sum_cols]
  rcases eq_or_lt_of_le (Finset.sum_nonneg (fun q _ => hN q) : (0 : ℝ) ≤ ∑ q, N q) with h | h
  · rw [← h]; simp
  · field_simp

/-- Gibbs form of `gm`. -/
lemma gm_eq (N : X × Y → ℝ) (hN : ∀ p, 0 ≤ N p) :
    gm N = ∑ p, N p * (Real.log (N p) - Real.log (qm N p)) := by
  have hterm : ∀ p : X × Y, N p * Real.log (qm N p) =
      N p * Real.log (∑ y, N (p.1, y)) + N p * Real.log (∑ x, N (x, p.2)) -
        N p * Real.log (∑ q, N q) := by
    intro p
    by_cases hp : N p = 0
    · simp [hp]
    · have hNp : 0 < N p := lt_of_le_of_ne (hN p) (Ne.symm hp)
      have h1 := lt_of_lt_of_le hNp (row_le N hN p)
      have h2 := lt_of_lt_of_le hNp (col_le N hN p)
      have h3 := lt_of_lt_of_le hNp (tot_le N hN p)
      unfold qm
      rw [Real.log_div (by positivity) h3.ne', Real.log_mul h1.ne' h2.ne']
      ring
  have h1 : ∑ p : X × Y, N p * Real.log (∑ y, N (p.1, y)) =
      ∑ x, (∑ y, N (x, y)) * Real.log (∑ y, N (x, y)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    dsimp only
    rw [← Finset.sum_mul]
  have h2 : ∑ p : X × Y, N p * Real.log (∑ x, N (x, p.2)) =
      ∑ y, (∑ x, N (x, y)) * Real.log (∑ x, N (x, y)) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    dsimp only
    rw [← Finset.sum_mul]
  have h3 : ∑ p : X × Y, N p * Real.log (∑ q, N q) = (∑ q, N q) * Real.log (∑ q, N q) := by
    rw [← Finset.sum_mul]
  have hsplit : ∑ p, N p * (Real.log (N p) - Real.log (qm N p)) =
      ∑ p, N p * Real.log (N p) - ∑ p, N p * Real.log (qm N p) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun p _ => by ring)
  rw [hsplit, Finset.sum_congr rfl (fun p _ => hterm p), Finset.sum_sub_distrib,
    Finset.sum_add_distrib, h1, h2, h3]
  unfold gm
  simp only [Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
  ring

lemma key_ineq (N : X × Y → ℝ) (hN : ∀ p, 0 ≤ N p) (p : X × Y) :
    N p * (Real.log (qm N p) - Real.log (N p)) ≤ qm N p - N p := by
  by_cases hp : N p = 0
  · rw [hp, zero_mul, sub_zero]; exact qm_nonneg N hN p
  · have hNp : 0 < N p := lt_of_le_of_ne (hN p) (Ne.symm hp)
    have hq := qm_pos N hN p hNp
    have h := Real.log_le_sub_one_of_pos (div_pos hq hNp)
    rw [Real.log_div hq.ne' hNp.ne'] at h
    have := mul_le_mul_of_nonneg_left h hNp.le
    have e : N p * (qm N p / N p - 1) = qm N p - N p := by field_simp
    linarith

lemma gm_nonneg (N : X × Y → ℝ) (hN : ∀ p, 0 ≤ N p) : 0 ≤ gm N := by
  rw [gm_eq N hN]
  have h := Finset.sum_le_sum (fun p (_ : p ∈ Finset.univ) => key_ineq N hN p)
  rw [Finset.sum_sub_distrib, sum_qm N hN, sub_self] at h
  have : ∑ p, N p * (Real.log (N p) - Real.log (qm N p)) =
      -∑ p, N p * (Real.log (qm N p) - Real.log (N p)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun p _ => by ring)
  rw [this]
  linarith

lemma gm_zero (N : X × Y → ℝ) (hN : ∀ p, 0 ≤ N p) (h0 : gm N = 0) :
    ∀ p, N p * (∑ q, N q) = (∑ y, N (p.1, y)) * (∑ x, N (x, p.2)) := by
  have hT0 : 0 ≤ ∑ q, N q := Finset.sum_nonneg (fun q _ => hN q)
  -- every term of the Gibbs inequality is an equality
  have hsum : ∑ p, ((qm N p - N p) - N p * (Real.log (qm N p) - Real.log (N p))) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_qm N hN, sub_self, zero_sub]
    have : ∑ p, N p * (Real.log (qm N p) - Real.log (N p)) = -gm N := by
      rw [gm_eq N hN, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun p _ => by ring)
    rw [this, h0, neg_zero, neg_zero]
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun p (_ : p ∈ Finset.univ) =>
    sub_nonneg.mpr (key_ineq N hN p))).mp hsum
  intro p
  have hp := hterm p (Finset.mem_univ p)
  by_cases hNp0 : N p = 0
  · simp only [hNp0, zero_mul, sub_zero] at hp
    -- `qm N p = 0`
    rcases eq_or_lt_of_le hT0 with hT | hT
    · have hall : ∀ q, N q = 0 := by
        intro q
        have := tot_le N hN q
        linarith [hN q]
      simp [hall]
    · unfold qm at hp
      rw [div_eq_zero_iff] at hp
      rcases hp with hp | hp
      · rw [hNp0, zero_mul, hp]
      · exact absurd hp hT.ne'
  · have hNp : 0 < N p := lt_of_le_of_ne (hN p) (Ne.symm hNp0)
    have hq := qm_pos N hN p hNp
    have hT : 0 < ∑ q, N q := lt_of_lt_of_le hNp (tot_le N hN p)
    -- `qm N p = N p`
    have heq : qm N p = N p := by
      by_contra hne
      have hratio : qm N p / N p ≠ 1 := by
        intro h1
        apply hne
        rw [div_eq_one_iff_eq hNp.ne'] at h1
        exact h1
      have hlt := Real.log_lt_sub_one_of_pos (div_pos hq hNp) hratio
      rw [Real.log_div hq.ne' hNp.ne'] at hlt
      have := mul_lt_mul_of_pos_left hlt hNp
      have e : N p * (qm N p / N p - 1) = qm N p - N p := by field_simp
      linarith
    unfold qm at heq
    field_simp at heq
    linarith

lemma gm_of_indep (N : X × Y → ℝ) (hN : ∀ p, 0 ≤ N p)
    (hind : ∀ p, N p * (∑ q, N q) = (∑ y, N (p.1, y)) * (∑ x, N (x, p.2))) : gm N = 0 := by
  rw [gm_eq N hN]
  apply Finset.sum_eq_zero
  intro p _
  by_cases hp : N p = 0
  · rw [hp, zero_mul]
  · have hNp : 0 < N p := lt_of_le_of_ne (hN p) (Ne.symm hp)
    have hT : 0 < ∑ q, N q := lt_of_lt_of_le hNp (tot_le N hN p)
    have : qm N p = N p := by
      unfold qm
      rw [← hind p]
      field_simp
    rw [this, sub_self, mul_zero]

lemma gm_smul (N : X × Y → ℝ) (t : ℝ) : gm (fun p => t * N p) = t * gm N := by
  unfold gm
  simp only [← Finset.mul_sum, Real.negMulLog_mul]
  have hr := sum_rows N
  have hc := sum_cols N
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hr, hc]
  ring

lemma gm_zero_fun : gm (fun _ : X × Y => (0 : ℝ)) = 0 := by
  have := gm_smul (fun _ : X × Y => (1 : ℝ)) 0
  simp only [zero_mul] at this
  rw [this]

lemma entropy_mul_log {α : Type*} [Fintype α] (f : α → ℝ) :
    entropy f * Real.log 2 = ∑ a, negMulLog (f a) := by
  unfold entropy
  rw [← Finset.sum_div]
  have : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp

lemma cmi_eq {W : Type*} [Fintype W] (p : X × Y × W → ℝ) :
    condMutualInfo p * Real.log 2 = ∑ w, gm (fun xy : X × Y => p (xy.1, xy.2, w)) := by
  unfold condMutualInfo
  rw [sub_mul, sub_mul, add_mul, entropy_mul_log, entropy_mul_log, entropy_mul_log,
    entropy_mul_log]
  unfold gm
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have e1 : ∑ ac : X × W, negMulLog (∑ b, p (ac.1, b, ac.2)) =
      ∑ w, ∑ x, negMulLog (∑ y, p (x, y, w)) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have e2 : ∑ bc : Y × W, negMulLog (∑ a, p (a, bc.1, bc.2)) =
      ∑ w, ∑ y, negMulLog (∑ x, p (x, y, w)) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have e3 : ∑ q : X × Y × W, negMulLog (p q) =
      ∑ w, ∑ xy : X × Y, negMulLog (p (xy.1, xy.2, w)) := by
    simp only [Fintype.sum_prod_type]
    calc ∑ x, ∑ y, ∑ w, negMulLog (p (x, y, w))
        = ∑ x, ∑ w, ∑ y, negMulLog (p (x, y, w)) :=
          Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
      _ = ∑ w, ∑ x, ∑ y, negMulLog (p (x, y, w)) := Finset.sum_comm
  have e4 : ∑ c : W, negMulLog (∑ a, ∑ b, p (a, b, c)) =
      ∑ w, negMulLog (∑ xy : X × Y, p (xy.1, xy.2, w)) := by
    simp only [Fintype.sum_prod_type]
  rw [e1, e2, e3, e4]

end A4F1

namespace A4F1b

open Real A4F1

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- The mixture of the slices of `P` with weights `u`. -/
noncomputable def Mix (P : X × Y × Z → ℝ) (u : Z → ℝ) : X × Y → ℝ :=
  fun xy => ∑ z, u z * P (xy.1, xy.2, z)

noncomputable def Gf (P : X × Y × Z → ℝ) (u : Z → ℝ) : ℝ := gm (Mix P u)

def Sset (P : X × Y × Z → ℝ) : Set ((Z → ℝ) × ℝ) := (fun u => (u, Gf P u)) '' stdSimplex ℝ Z

noncomputable def slice {W : Type*} (P : X × Y × Z → ℝ) (κ : Z → W → ℝ) (w : W) : X × Y → ℝ :=
  fun xy => degrade P κ (xy.1, xy.2, w)

lemma cmi_degrade {W : Type*} [Fintype W] (P : X × Y × Z → ℝ) (κ : Z → W → ℝ) :
    condMutualInfo (degrade P κ) * Real.log 2 = ∑ w, gm (slice P κ w) :=
  cmi_eq _

lemma slice_nonneg {W : Type*} [Fintype W] (P : X × Y × Z → ℝ) (hP : ∀ q, 0 ≤ P q)
    (κ : Z → W → ℝ) (hκ : IsChannel κ) (w : W) : ∀ xy, 0 ≤ slice P κ w xy := by
  intro xy
  unfold slice degrade
  exact Finset.sum_nonneg (fun z _ => mul_nonneg (hP _) ((hκ z).1 w))

lemma cmi_nonneg {W : Type*} [Fintype W] (P : X × Y × Z → ℝ) (hP : ∀ q, 0 ≤ P q)
    (κ : Z → W → ℝ) (hκ : IsChannel κ) : 0 ≤ condMutualInfo (degrade P κ) := by
  have h := cmi_degrade P κ
  have hs : 0 ≤ ∑ w, gm (slice P κ w) :=
    Finset.sum_nonneg (fun w _ => gm_nonneg _ (slice_nonneg P hP κ hκ w))
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_contra hneg
  push Not at hneg
  have : condMutualInfo (degrade P κ) * Real.log 2 < 0 := mul_neg_of_neg_of_pos hneg hlog
  linarith

lemma slice_eq_smul_mix {W : Type*} (P : X × Y × Z → ℝ) (κ : Z → W → ℝ) (w : W) (t : ℝ)
    (ht : t ≠ 0) : slice P κ w = fun xy => t * Mix P (fun z => κ z w / t) xy := by
  funext xy
  unfold slice degrade Mix
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  field_simp

/-- Each channel gives a point of the convex hull of `Sset P`. -/
lemma pt_mem (P : X × Y × Z → ℝ) (hZ : 0 < Fintype.card Z) {k : ℕ} (κ : Z → Fin k → ℝ)
    (hκ : IsChannel κ) :
    ((fun _ => (1 : ℝ) / Fintype.card Z),
      condMutualInfo (degrade P κ) * Real.log 2 / Fintype.card Z) ∈ convexHull ℝ (Sset P) := by
  have hZr : (0 : ℝ) < Fintype.card Z := by exact_mod_cast hZ
  set t : Fin k → ℝ := fun j => ∑ z, κ z j with ht
  have ht0 : ∀ j, 0 ≤ t j := fun j => Finset.sum_nonneg (fun z _ => (hκ z).1 j)
  have hκle : ∀ z j, κ z j ≤ t j := fun z j =>
    Finset.single_le_sum (f := fun z => κ z j) (fun z _ => (hκ z).1 j) (Finset.mem_univ z)
  set u0 : Z → ℝ := fun _ => 1 / Fintype.card Z with hu0
  have hu0mem : u0 ∈ stdSimplex ℝ Z := by
    refine ⟨fun _ => by positivity, ?_⟩
    simp only [hu0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  set u : Fin k → Z → ℝ := fun j => if t j = 0 then u0 else fun z => κ z j / t j with hu
  have humem : ∀ j, u j ∈ stdSimplex ℝ Z := by
    intro j
    by_cases hj : t j = 0
    · simp only [hu, if_pos hj]; exact hu0mem
    · simp only [hu, if_neg hj]
      have htj : 0 < t j := lt_of_le_of_ne (ht0 j) (Ne.symm hj)
      refine ⟨fun z => div_nonneg ((hκ z).1 j) htj.le, ?_⟩
      rw [← Finset.sum_div]
      exact div_self hj
  have hsumt : ∑ j, t j = Fintype.card Z := by
    simp only [ht]
    rw [Finset.sum_comm]
    simp [fun z => (hκ z).2]
  rw [convexHull_eq]
  refine ⟨Fin k, Finset.univ, fun j => t j / Fintype.card Z, fun j => (u j, Gf P (u j)),
    fun j _ => div_nonneg (ht0 j) hZr.le, ?_, fun j _ => ⟨u j, humem j, rfl⟩, ?_⟩
  · rw [← Finset.sum_div, hsumt, div_self hZr.ne']
  · rw [Finset.centerMass_eq_of_sum_1 _ _ (by rw [← Finset.sum_div, hsumt, div_self hZr.ne'])]
    ext
    · -- first component
      rename_i z
      simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have : ∀ j, t j / Fintype.card Z * u j z = κ z j / Fintype.card Z := by
        intro j
        by_cases hj : t j = 0
        · have hκ0 : κ z j = 0 := le_antisymm (hj ▸ hκle z j) ((hκ z).1 j)
          simp [hj, hκ0]
        · simp only [hu, if_neg hj]
          field_simp
      rw [Finset.sum_congr rfl (fun j _ => this j), ← Finset.sum_div, (hκ z).2]
    · -- second component
      simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul]
      rw [cmi_degrade, Finset.sum_div]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases hj : t j = 0
      · have hsl : slice P κ j = fun _ => 0 := by
          funext xy
          unfold slice degrade
          apply Finset.sum_eq_zero
          intro z _
          have hκ0 : κ z j = 0 := le_antisymm (hj ▸ hκle z j) ((hκ z).1 j)
          rw [hκ0, mul_zero]
        rw [hsl, gm_zero_fun, hj]
        simp
      · simp only [hu, if_neg hj]
        rw [slice_eq_smul_mix P κ j (t j) hj, gm_smul]
        unfold Gf
        field_simp

/-- Carathéodory: a point of the hull is realised by a channel with `|Z| + 2` outputs. -/
lemma reduce (P : X × Y × Z → ℝ) (hZ : 0 < Fintype.card Z) (v : ℝ)
    (hv : ((fun _ => (1 : ℝ) / Fintype.card Z), v) ∈ convexHull ℝ (Sset P)) :
    ∃ κ' : Z → Fin (Fintype.card Z + 2) → ℝ, IsChannel κ' ∧
      condMutualInfo (degrade P κ') * Real.log 2 = Fintype.card Z * v := by
  have hZr : (0 : ℝ) < Fintype.card Z := by exact_mod_cast hZ
  obtain ⟨ι, hι, zz, ww, hrange, hai, hwpos, hwsum, hcomb⟩ :=
    eq_pos_convex_span_of_mem_convexHull hv
  have hcard : Fintype.card ι ≤ Fintype.card Z + 2 := by
    have h1 := hai.card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range zz)) ≤
        Module.finrank ℝ ((Z → ℝ) × ℝ) := Submodule.finrank_le _
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_self] at h2
    omega
  -- the points
  have hpt : ∀ i, ∃ u ∈ stdSimplex ℝ Z, (u, Gf P u) = zz i := fun i => hrange ⟨i, rfl⟩
  choose u hu hzu using hpt
  set e : ι → Fin (Fintype.card Z + 2) := fun i => Fin.castLE hcard (Fintype.equivFin ι i)
    with he
  have heinj : Function.Injective e := by
    intro i j hij
    simp only [he] at hij
    exact (Fintype.equivFin ι).injective (Fin.castLE_injective hcard hij)
  have hfst : ∀ z, ∑ i, ww i * u i z = 1 / Fintype.card Z := by
    intro z
    have := congrArg (fun x : (Z → ℝ) × ℝ => x.1 z) hcomb
    simp only [Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← hzu i]
  have hsnd : ∑ i, ww i * Gf P (u i) = v := by
    have := congrArg (fun x : (Z → ℝ) × ℝ => x.2) hcomb
    simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← hzu i]
  set κ' : Z → Fin (Fintype.card Z + 2) → ℝ := fun z j =>
    ∑ i, if e i = j then (Fintype.card Z : ℝ) * ww i * u i z else 0 with hκ'
  refine ⟨κ', ?_, ?_⟩
  · intro z
    refine ⟨fun j => Finset.sum_nonneg (fun i _ => ?_), ?_⟩
    · split_ifs
      · exact mul_nonneg (mul_nonneg hZr.le (hwpos i).le) ((hu i).1 z)
      · exact le_refl 0
    · simp only [hκ']
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
      simp only [mul_assoc]
      rw [← Finset.mul_sum, hfst z]
      field_simp
  · rw [cmi_degrade]
    -- the slices
    have hslice : ∀ j, slice P κ' j = fun xy =>
        ∑ i, if e i = j then (Fintype.card Z : ℝ) * ww i * Mix P (u i) xy else 0 := by
      intro j
      funext xy
      simp only [slice, degrade, hκ', Mix]
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      split_ifs
      · refine Finset.sum_congr rfl (fun z _ => ?_)
        ring
      · simp
    have hgm : ∀ j, gm (slice P κ' j) =
        ∑ i, if e i = j then (Fintype.card Z : ℝ) * ww i * Gf P (u i) else 0 := by
      intro j
      rw [hslice j]
      by_cases hj : ∃ i, e i = j
      · obtain ⟨i0, hi0⟩ := hj
        have h1 : (fun xy => ∑ i, if e i = j then (Fintype.card Z : ℝ) * ww i * Mix P (u i) xy
            else 0) = fun xy => ((Fintype.card Z : ℝ) * ww i0) * Mix P (u i0) xy := by
          funext xy
          rw [Finset.sum_eq_single i0]
          · rw [if_pos hi0]
          · intro i _ hne
            rw [if_neg]
            intro h
            exact hne (heinj (h.trans hi0.symm))
          · intro h; exact absurd (Finset.mem_univ i0) h
        rw [h1, gm_smul, Finset.sum_eq_single i0]
        · rw [if_pos hi0]; unfold Gf; ring
        · intro i _ hne
          rw [if_neg]
          intro h
          exact hne (heinj (h.trans hi0.symm))
        · intro h; exact absurd (Finset.mem_univ i0) h
      · push Not at hj
        have h1 : (fun xy => ∑ i, if e i = j then (Fintype.card Z : ℝ) * ww i * Mix P (u i) xy
            else 0) = fun _ => 0 := by
          funext xy
          apply Finset.sum_eq_zero
          intro i _
          rw [if_neg (hj i)]
        rw [h1, gm_zero_fun]
        symm
        apply Finset.sum_eq_zero
        intro i _
        rw [if_neg (hj i)]
    rw [Finset.sum_congr rfl (fun j _ => hgm j), Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp only [mul_assoc]
    rw [← Finset.mul_sum, hsnd]

end A4F1b


open A4F1 A4F1b in
theorem f1_nonneg {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (P : X × Y × Z → ℝ) (hP0 : ∀ q, 0 ≤ P q) : 0 ≤ intrinsicInfo P := by
  unfold intrinsicInfo
  refine le_iInf (fun k => le_iInf (fun κ => le_iInf (fun hκ => ?_)))
  exact_mod_cast cmi_nonneg P hP0 κ hκ

open A4F1 A4F1b in
theorem f1_forward {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (P : X × Y × Z → ℝ) (hP0 : ∀ q, 0 ≤ P q) (hZ : 0 < Fintype.card Z)
    (h0 : intrinsicInfo P = 0) :
    ∃ (k : ℕ) (κ : Z → Fin k → ℝ), IsChannel κ ∧ CondIndep (degrade P κ) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- the compact set of channels with `|Z| + 2` outputs
  have hcomp : IsCompact {κ : Z → Fin (Fintype.card Z + 2) → ℝ | IsChannel κ} := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have hset : {κ : Z → Fin (Fintype.card Z + 2) → ℝ | IsChannel κ} =
          ⋂ z, ((⋂ j, {κ : Z → Fin (Fintype.card Z + 2) → ℝ | 0 ≤ κ z j}) ∩
            {κ | ∑ j, κ z j = 1}) := by
        ext κ
        simp only [Set.mem_setOf_eq, IsChannel, Set.mem_iInter, Set.mem_inter_iff]
      rw [hset]
      refine isClosed_iInter (fun z => IsClosed.inter
        (isClosed_iInter (fun j => isClosed_le continuous_const (by fun_prop)))
        (isClosed_eq (by fun_prop) continuous_const))
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1, fun κ hκ => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun z =>
        (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun j => ?_))
      have h1 := (hκ z).1 j
      have h2 : κ z j ≤ ∑ j', κ z j' :=
        Finset.single_le_sum (f := fun j' => κ z j') (fun j' _ => (hκ z).1 j') (Finset.mem_univ j)
      rw [(hκ z).2] at h2
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
  have hne : ({κ : Z → Fin (Fintype.card Z + 2) → ℝ | IsChannel κ}).Nonempty := by
    refine ⟨fun _ j => if j = 0 then 1 else 0, fun z => ⟨fun j => ?_, ?_⟩⟩
    · dsimp only
      split_ifs <;> norm_num
    · simp
  have hcont : Continuous (fun κ : Z → Fin (Fintype.card Z + 2) → ℝ =>
      condMutualInfo (degrade P κ)) := by
    unfold condMutualInfo entropy degrade
    fun_prop
  obtain ⟨κs, hκs, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  have hzero : condMutualInfo (degrade P κs) = 0 := by
    by_contra hne0
    have hpos : 0 < condMutualInfo (degrade P κs) :=
      lt_of_le_of_ne (cmi_nonneg P hP0 κs hκs) (Ne.symm hne0)
    have hlt0 : intrinsicInfo P < ((condMutualInfo (degrade P κs) : ℝ) : EReal) := by
      rw [h0]; exact_mod_cast hpos
    unfold intrinsicInfo at hlt0
    rw [iInf_lt_iff] at hlt0
    obtain ⟨k, hk⟩ := hlt0
    rw [iInf_lt_iff] at hk
    obtain ⟨κ, hκ⟩ := hk
    rw [iInf_lt_iff] at hκ
    obtain ⟨hκc, hlt⟩ := hκ
    have hlt' : condMutualInfo (degrade P κ) < condMutualInfo (degrade P κs) := by
      exact_mod_cast hlt
    obtain ⟨κ', hκ'c, hκ'v⟩ := reduce P hZ _ (pt_mem P hZ κ hκc)
    have hZr : (0 : ℝ) < Fintype.card Z := by exact_mod_cast hZ
    have heq : condMutualInfo (degrade P κ') = condMutualInfo (degrade P κ) := by
      have h2 : condMutualInfo (degrade P κ') * Real.log 2 =
          condMutualInfo (degrade P κ) * Real.log 2 := by
        rw [hκ'v]; field_simp
      exact mul_right_cancel₀ hlog.ne' h2
    have hle := hmin hκ'c
    simp only [Set.mem_setOf_eq] at hle
    linarith
  refine ⟨Fintype.card Z + 2, κs, hκs, ?_⟩
  have hsum : ∑ w, gm (slice P κs w) = 0 := by rw [← cmi_degrade, hzero, zero_mul]
  have hall := (Finset.sum_eq_zero_iff_of_nonneg
    (fun w _ => gm_nonneg _ (slice_nonneg P hP0 κs hκs w))).mp hsum
  intro a b c
  have h := gm_zero _ (slice_nonneg P hP0 κs hκs c) (hall c (Finset.mem_univ c)) (a, b)
  simp only [slice] at h
  rw [Fintype.sum_prod_type] at h
  exact h


namespace A4Minor

lemma slice_zero {α β γ : Type*} [Fintype α] [Fintype β] (p : α × β × γ → ℝ)
    (hp : ∀ q, 0 ≤ p q) (c : γ) (hT : ∑ a, ∑ b, p (a, b, c) = 0) (x : α) (y : β) :
    p (x, y, c) = 0 := by
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
    Finset.sum_nonneg (fun b _ => hp (a, b, c)))).mp hT x (Finset.mem_univ x)
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hp (x, b, c))).mp h1 y (Finset.mem_univ y)

lemma minor {α β γ : Type*} [Fintype α] [Fintype β] (p : α × β × γ → ℝ)
    (hp : ∀ q, 0 ≤ p q) (h : CondIndep p) (c : γ) (x1 x2 : α) (y1 y2 : β) :
    p (x1, y1, c) * p (x2, y2, c) = p (x1, y2, c) * p (x2, y1, c) := by
  by_cases hT : ∑ a, ∑ b, p (a, b, c) = 0
  · rw [slice_zero p hp c hT x1 y1, slice_zero p hp c hT x1 y2]; ring
  · have e1 := h x1 y1 c
    have e2 := h x2 y2 c
    have e3 := h x1 y2 c
    have e4 := h x2 y1 c
    have key : (p (x1, y1, c) * p (x2, y2, c) - p (x1, y2, c) * p (x2, y1, c)) *
        (∑ a, ∑ b, p (a, b, c)) ^ 2 = 0 := by
      have : (p (x1, y1, c) * p (x2, y2, c) - p (x1, y2, c) * p (x2, y1, c)) *
          (∑ a, ∑ b, p (a, b, c)) ^ 2 =
          (p (x1, y1, c) * (∑ a, ∑ b, p (a, b, c))) * (p (x2, y2, c) * (∑ a, ∑ b, p (a, b, c))) -
          (p (x1, y2, c) * (∑ a, ∑ b, p (a, b, c))) * (p (x2, y1, c) * (∑ a, ∑ b, p (a, b, c))) := by
        ring
      rw [this, e1, e2, e3, e4]; ring
    rcases mul_eq_zero.mp key with h' | h'
    · linarith
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h') hT

lemma cycle3 {α β γ : Type*} [Fintype α] [Fintype β] (p : α × β × γ → ℝ)
    (hp : ∀ q, 0 ≤ p q) (h : CondIndep p) (c : γ) (x0 x1 x2 : α) (y0 y1 y2 : β) :
    p (x0, y2, c) * p (x2, y1, c) * p (x1, y0, c) =
      p (x0, y0, c) * p (x1, y1, c) * p (x2, y2, c) := by
  by_cases hT : ∑ a, ∑ b, p (a, b, c) = 0
  · rw [slice_zero p hp c hT x0 y2, slice_zero p hp c hT x0 y0]; ring
  · have e1 := h x0 y2 c
    have e2 := h x2 y1 c
    have e3 := h x1 y0 c
    have e4 := h x0 y0 c
    have e5 := h x1 y1 c
    have e6 := h x2 y2 c
    set T := ∑ a, ∑ b, p (a, b, c)
    have key : (p (x0, y2, c) * p (x2, y1, c) * p (x1, y0, c) -
        p (x0, y0, c) * p (x1, y1, c) * p (x2, y2, c)) * T ^ 3 = 0 := by
      have : (p (x0, y2, c) * p (x2, y1, c) * p (x1, y0, c) -
          p (x0, y0, c) * p (x1, y1, c) * p (x2, y2, c)) * T ^ 3 =
          (p (x0, y2, c) * T) * (p (x2, y1, c) * T) * (p (x1, y0, c) * T) -
          (p (x0, y0, c) * T) * (p (x1, y1, c) * T) * (p (x2, y2, c) * T) := by ring
      rw [this, e1, e2, e3, e4, e5, e6]; ring
    rcases mul_eq_zero.mp key with h' | h'
    · linarith
    · exact absurd (pow_eq_zero_iff three_ne_zero |>.mp h') hT

end A4Minor

open A4Minor in
/-- Eq. (H.7), arXiv:2607.25838v2, p. 14: the Renner–Wolf candidate has positive intrinsic
information for every `a ≥ 0`. -/
theorem solution (a : ℝ) (ha : 0 ≤ a) : 0 < intrinsicInfo (rwSource a) := by
  have hc : 0 < rwConst a := by unfold rwConst; positivity
  have hM : ∀ s x y, 0 ≤ rwSharedSlice s x y := by
    intro s x y
    unfold rwSharedSlice
    fin_cases s <;> fin_cases x <;> fin_cases y <;> simp <;> norm_num
  have hP0 : ∀ q, 0 ≤ rwSource a q := by
    rintro ⟨x, y, z⟩
    rcases z with s | c
    · exact mul_nonneg hc.le (hM s x y)
    · show 0 ≤ (if c.1 = (x, y) then rwConst a * a else 0)
      split_ifs
      · exact mul_nonneg hc.le ha
      · exact le_refl 0
  refine lt_of_le_of_ne (f1_nonneg _ hP0) (fun h => ?_)
  obtain ⟨k, κ, hκ, hind⟩ := f1_forward _ hP0 (by simp) h.symm
  -- entries of the degraded slices outside the cross cells
  have hdeg : ∀ (x y : Fin 4), ¬ IsCrossCell (x, y) → ∀ w,
      degrade (rwSource a) κ (x, y, w) =
        rwConst a * (rwSharedSlice 0 x y * κ (Sum.inl 0) w + rwSharedSlice 1 x y * κ (Sum.inl 1) w) := by
    intro x y hxy w
    unfold degrade
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    have h2 : ∑ c : {p : Fin 4 × Fin 4 // IsCrossCell p}, rwSource a (x, y, Sum.inr c) * κ (Sum.inr c) w = 0 := by
      apply Finset.sum_eq_zero
      intro c _
      have : rwSource a (x, y, Sum.inr c) = 0 := by
        show (if c.1 = (x, y) then rwConst a * a else 0) = 0
        rw [if_neg]
        intro hc1
        exact hxy (hc1 ▸ c.2)
      rw [this, zero_mul]
    rw [h2, add_zero]
    show rwConst a * rwSharedSlice 0 x y * κ (Sum.inl 0) w + rwConst a * rwSharedSlice 1 x y * κ (Sum.inl 1) w = _
    ring
  have hnc : ∀ x y : Fin 4, ((x : ℕ) < 2 ∧ (y : ℕ) < 2) ∨ (2 ≤ (x : ℕ) ∧ 2 ≤ (y : ℕ)) →
      ¬ IsCrossCell (x, y) := by
    intro x y hxy hcc
    unfold IsCrossCell at hcc
    simp only at hcc
    omega
  have hzero : ∀ w, κ (Sum.inl 0) w = 0 := by
    intro w
    have hnn : ∀ q, 0 ≤ degrade (rwSource a) κ q :=
      fun q => Finset.sum_nonneg (fun z _ => mul_nonneg (hP0 _) ((hκ z).1 _))
    have m1 : degrade (rwSource a) κ (0, 0, w) * degrade (rwSource a) κ (1, 1, w) =
        degrade (rwSource a) κ (0, 1, w) * degrade (rwSource a) κ (1, 0, w) :=
      minor _ hnn hind w 0 1 0 1
    have m2 : degrade (rwSource a) κ (2, 2, w) * degrade (rwSource a) κ (3, 3, w) =
        degrade (rwSource a) κ (2, 3, w) * degrade (rwSource a) κ (3, 2, w) :=
      minor _ hnn hind w 2 3 2 3
    rw [hdeg 0 0 (hnc 0 0 (by decide)), hdeg 1 1 (hnc 1 1 (by decide)),
      hdeg 0 1 (hnc 0 1 (by decide)), hdeg 1 0 (hnc 1 0 (by decide))] at m1
    rw [hdeg 2 2 (hnc 2 2 (by decide)), hdeg 3 3 (hnc 3 3 (by decide)),
      hdeg 2 3 (hnc 2 3 (by decide)), hdeg 3 2 (hnc 3 2 (by decide))] at m2
    simp [rwSharedSlice] at m1 m2
    have h0 := (hκ (Sum.inl 0)).1 w
    have h1 := (hκ (Sum.inl 1)).1 w
    rcases m2 with (hc0 | h2) | (hc0 | h2)
    · exact absurd hc0 hc.ne'
    · exact h2
    · exact absurd hc0 hc.ne'
    · rw [h2] at m1
      have hsq : (rwConst a * (8⁻¹ * κ (Sum.inl 0) w)) ^ 2 = 0 := by
        rw [sq]; rw [m1]; ring
      have := pow_eq_zero_iff two_ne_zero |>.mp hsq
      rcases mul_eq_zero.mp this with h3 | h3
      · exact absurd h3 hc.ne'
      · rcases mul_eq_zero.mp h3 with h4 | h4
        · norm_num at h4
        · exact h4
  have hs := (hκ (Sum.inl 0)).2
  rw [Finset.sum_eq_zero (fun w _ => hzero w)] at hs
  exact zero_ne_one hs
