-- Prove2me | solution 1 for SymBreakQGT.lemma_J_20
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T12:45:17.622484+00:00
-- url     : https://prove2.me/submissions/39e29e24-33f1-4f82-8ab5-1c740ef85c21

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic
import Definitions.hex_ac.hex_3b.Def_SymBreakQGT_QLAN
import Definitions.hex_29.hex_d3.Def_SymBreakQGT_SchurBlock
import Definitions.hex_cf.hex_3f.Def_SymBreakQGT_Excitation

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

open SymBreakQGT OneHalfDeFinetti

namespace J20Aux

variable {D : ℕ}

/-- `⊗_c M_c` on `H^{⊗n}` (slots = cells). -/
def tprod {lam : Fin D → ℕ} (M : Cell lam → Matrix (Fin D) (Fin D) ℂ) :
    Matrix (SlotIdx lam) (SlotIdx lam) ℂ :=
  Matrix.of fun x y => ∏ c, M c (x c) (y c)

lemma tprod_mul {lam : Fin D → ℕ} (M N : Cell lam → Matrix (Fin D) (Fin D) ℂ) :
    tprod M * tprod N = tprod (fun c => M c * N c) := by
  classical
  ext x z
  simp only [tprod, Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.prod_mul_distrib]

lemma dpi_eq {lam : Fin D → ℕ} (X : Matrix (Fin D) (Fin D) ℂ) :
    dpi lam X = ∑ c0, tprod (Function.update (fun _ => (1 : Matrix (Fin D) (Fin D) ℂ)) c0 X) := by
  classical
  ext x y
  simp only [dpi, tprod, Matrix.of_apply, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro c0 _
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c0)]
  simp only [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro c hc
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hc)]
  simp [Matrix.one_apply]

lemma cellPow_mul_dpi {lam : Fin D → ℕ} (h X : Matrix (Fin D) (Fin D) ℂ) (hh : hᴴ * h = 1) :
    cellPow lam h * dpi lam X = dpi lam (h * X * hᴴ) * cellPow lam h := by
  classical
  rw [dpi_eq, dpi_eq, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c0 _
  rw [show cellPow lam h = tprod (fun _ => h) from rfl, tprod_mul, tprod_mul]
  congr 1
  funext c
  by_cases hc : c = c0
  · subst hc
    simp [Matrix.mul_assoc, hh]
  · simp [Function.update_of_ne hc]

lemma cellPow_mul {lam : Fin D → ℕ} (A B : Matrix (Fin D) (Fin D) ℂ) :
    cellPow lam A * cellPow lam B = cellPow lam (A * B) := by
  rw [show cellPow lam A = tprod (fun _ => A) from rfl,
    show cellPow lam B = tprod (fun _ => B) from rfl, tprod_mul]
  rfl

lemma cellPow_one {lam : Fin D → ℕ} : cellPow lam (1 : Matrix (Fin D) (Fin D) ℂ) = 1 := by
  classical
  ext x y
  simp only [cellPow, Matrix.of_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [if_neg hxy]
    obtain ⟨c, hc⟩ : ∃ c, x c ≠ y c := by
      by_contra hne
      exact hxy (funext fun c => by_contra fun h => hne ⟨c, h⟩)
    exact Finset.prod_eq_zero (Finset.mem_univ c) (by simp [hc])

lemma cellPow_conjTranspose {lam : Fin D → ℕ} (A : Matrix (Fin D) (Fin D) ℂ) :
    (cellPow lam A)ᴴ = cellPow lam Aᴴ := by
  ext x y
  simp [cellPow, Matrix.conjTranspose_apply, star_prod]

lemma dpi_add {lam : Fin D → ℕ} (X Y : Matrix (Fin D) (Fin D) ℂ) :
    dpi lam (X + Y) = dpi lam X + dpi lam Y := by
  ext x y
  simp [dpi, add_mul, Finset.sum_add_distrib]

lemma dpi_smul {lam : Fin D → ℕ} (a : ℂ) (X : Matrix (Fin D) (Fin D) ℂ) :
    dpi lam (a • X) = a • dpi lam X := by
  ext x y
  simp [dpi, Finset.mul_sum, mul_assoc]

lemma dpi_zero {lam : Fin D → ℕ} : dpi lam (0 : Matrix (Fin D) (Fin D) ℂ) = 0 := by
  ext x y
  simp [dpi]

lemma dpi_sum {lam : Fin D → ℕ} {ι : Type*} (s : Finset ι) (X : ι → Matrix (Fin D) (Fin D) ℂ) :
    dpi lam (∑ i ∈ s, X i) = ∑ i ∈ s, dpi lam (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dpi_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dpi_add, ih]


lemma conj_single_support {μ : Fin D → ℝ} (h : Matrix (Fin D) (Fin D) ℂ) (hh : h ∈ lAlg μ)
    (p q u v : Fin D) (hY : (h * Matrix.single u v (1:ℂ) * hᴴ) p q ≠ 0) : μ p = μ u ∧ μ q = μ v := by
  have hh' : ∀ i j, μ i ≠ μ j → h i j = 0 := hh
  rw [Matrix.mul_apply] at hY
  obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hY
  rw [Matrix.mul_apply, Finset.sum_mul] at ht
  obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  rw [Matrix.single_apply] at hs
  by_cases hst : u = s ∧ v = t
  · obtain ⟨rfl, rfl⟩ := hst
    constructor
    · by_contra hne
      apply hs
      rw [hh' _ _ hne]
      simp
    · by_contra hne
      apply hs
      rw [Matrix.conjTranspose_apply, hh' q v hne]
      simp
  · exact absurd (by simp [hst]) hs

lemma blockAvg_congr {μ : Fin D → ℝ} {lam : Fin D → ℕ} {k k' : Fin D} (h : μ k = μ k') :
    blockAvg μ lam k = blockAvg μ lam k' := by
  unfold blockAvg
  rw [h]

lemma Lmat_single {μ : Fin D → ℝ} {lam : Fin D → ℕ} (b : JMode μ) :
    Lmat μ lam (Pi.single b 1) =
      ((Real.sqrt (blockGap μ lam b.1.1 b.1.2))⁻¹ : ℂ) • Matrix.single b.1.2 b.1.1 (1:ℂ) := by
  classical
  unfold Lmat
  rw [Finset.sum_eq_single b]
  · simp
  · intro j _ hj
    simp [Pi.single_apply, hj]
  · intro hb
    exact absurd (Finset.mem_univ b) hb

lemma hAct_single (μ : Fin D → ℝ) (h : Matrix (Fin D) (Fin D) ℂ) (b a : JMode μ) :
    hAct μ h (Pi.single b 1) a = (h * Matrix.single b.1.2 b.1.1 (1:ℂ) * hᴴ) a.1.2 a.1.1 := by
  classical
  unfold hAct
  have hs : (∑ i : JMode μ, (Pi.single b (1:ℂ) : JMode μ → ℂ) i • Matrix.single i.1.2 i.1.1 (1 : ℂ))
      = Matrix.single b.1.2 b.1.1 1 := by
    rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hj
      simp [Pi.single_apply, hj]
    · intro hb
      exact absurd (Finset.mem_univ b) hb
  rw [hs]


lemma conj_Lmat_single {μ : Fin D → ℝ} {lam : Fin D → ℕ} (h : Matrix (Fin D) (Fin D) ℂ)
    (hh : h ∈ lAlg μ) (b : JMode μ) :
    h * Lmat μ lam (Pi.single b 1) * hᴴ =
      ∑ a : JMode μ, hAct μ h (Pi.single b 1) a • Lmat μ lam (Pi.single a 1) := by
  classical
  ext p q
  simp only [Lmat_single, hAct_single, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul]
  set Y := h * Matrix.single b.1.2 b.1.1 (1:ℂ) * hᴴ with hYdef
  by_cases hpq : μ p < μ q
  · let a0 : JMode μ := ⟨(q, p), hpq⟩
    rw [Finset.sum_eq_single a0]
    · have e1 : a0.1.1 = q := rfl
      have e2 : a0.1.2 = p := rfl
      rw [e1, e2, Matrix.single_apply_same, mul_one]
      by_cases hY : Y p q = 0
      · rw [hY]
        ring
      · obtain ⟨h1, h2⟩ := conj_single_support h hh p q _ _ hY
        have : blockGap μ lam q p = blockGap μ lam b.1.1 b.1.2 := by
          unfold blockGap
          rw [blockAvg_congr h1, blockAvg_congr h2]
        rw [this]
        ring
    · intro a _ ha
      rw [Matrix.single_apply, if_neg]
      · ring
      · rintro ⟨h1, h2⟩
        exact ha (Subtype.ext (Prod.ext h2 h1))
    · intro h0
      exact absurd (Finset.mem_univ a0) h0
  · have hY : Y p q = 0 := by
      by_contra hY
      obtain ⟨h1, h2⟩ := conj_single_support h hh p q _ _ hY
      apply hpq
      rw [h1, h2]
      exact b.2
    rw [hY, mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro a _
    rw [Matrix.single_apply, if_neg]
    · ring
    · rintro ⟨h1, h2⟩
      apply hpq
      rw [← h1, ← h2]
      exact a.2

lemma cellPow_mul_Cj {μ : Fin D → ℝ} {lam : Fin D → ℕ} (h : Matrix (Fin D) (Fin D) ℂ)
    (hh : h ∈ lAlg μ) (hu : hᴴ * h = 1) (b : JMode μ) :
    cellPow lam h * Cj μ lam b =
      (∑ a : JMode μ, hAct μ h (Pi.single b 1) a • Cj μ lam a) * cellPow lam h := by
  unfold Cj Clam
  rw [cellPow_mul_dpi h _ hu, conj_Lmat_single h hh b, dpi_sum]
  simp_rw [dpi_smul]

lemma cellPow_mul_chain {μ : Fin D → ℝ} {lam : Fin D → ℕ} (h : Matrix (Fin D) (Fin D) ℂ)
    (hh : h ∈ lAlg μ) (hu : hᴴ * h = 1) : ∀ {k : ℕ} (β : Fin k → JMode μ),
    cellPow lam h * chainC μ lam β =
      (List.ofFn fun i => ∑ a : JMode μ, hAct μ h (Pi.single (β i) 1) a • Cj μ lam a).prod *
        cellPow lam h
  | 0, β => by simp [chainC]
  | k + 1, β => by
    have ih := cellPow_mul_chain (lam := lam) h hh hu (fun i : Fin k => β i.succ)
    unfold chainC at ih ⊢
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, ← Matrix.mul_assoc,
      cellPow_mul_Cj h hh hu, Matrix.mul_assoc, ih, Matrix.mul_assoc]

lemma prod_ofFn_sum {R : Type*} [Ring R] [Algebra ℂ R] {J : Type*} [Fintype J] :
    ∀ (k : ℕ) (c : Fin k → J → ℂ) (f : J → R),
    (List.ofFn fun i => ∑ a, c i a • f a).prod =
      ∑ α : Fin k → J, (∏ i, c i (α i)) • (List.ofFn fun i => f (α i)).prod
  | 0, c, f => by simp
  | k + 1, c, f => by
    rw [List.ofFn_succ, List.prod_cons, prod_ofFn_sum k (fun i => c i.succ) f]
    rw [← (Fin.consEquiv (fun _ => J)).sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro α' _
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      List.ofFn_succ, List.prod_cons, smul_mul_smul_comm]


lemma cellPow_Vexc {μ : Fin D → ℝ} {lam : Fin D → ℕ} (h : Matrix (Fin D) (Fin D) ℂ)
    (hh : h ∈ lAlg μ) (hu : hᴴ * h = 1) (k : ℕ) (u : TensK μ lam k) :
    cellPow lam h *ᵥ Vexc μ lam k u = Vexc μ lam k (hTens μ lam h u) := by
  have key : ∀ β : Fin k → JMode μ, cellPow lam h *ᵥ (chainC μ lam β *ᵥ u β) =
      ∑ α : Fin k → JMode μ, (∏ i, hAct μ h (Pi.single (β i) 1) (α i)) •
        (chainC μ lam α *ᵥ (cellPow lam h *ᵥ u β)) := by
    intro β
    rw [Matrix.mulVec_mulVec, cellPow_mul_chain h hh hu β, prod_ofFn_sum, ← Matrix.mulVec_mulVec,
      Matrix.sum_mulVec]
    apply Finset.sum_congr rfl
    intro α _
    rw [Matrix.smul_mulVec]
    rfl
  unfold Vexc hTens
  rw [Matrix.mulVec_smul, Matrix.mulVec_sum]
  congr 1
  simp_rw [key]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro α _
  rw [Matrix.mulVec_sum, Matrix.mulVec_sum]
  apply Finset.sum_congr rfl
  intro β _
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul]

lemma vinner_cellPow {lam : Fin D → ℕ} (h : Matrix (Fin D) (Fin D) ℂ) (hu : hᴴ * h = 1)
    (a b : SlotIdx lam → ℂ) : vinner (cellPow lam h *ᵥ a) (cellPow lam h *ᵥ b) = vinner a b := by
  have h1 : (cellPow lam h)ᴴ * cellPow lam h = 1 := by
    rw [cellPow_conjTranspose, cellPow_mul, hu, cellPow_one]
  have e : ∀ u v : SlotIdx lam → ℂ, vinner u v = star u ⬝ᵥ v := by
    intro u v
    rfl
  rw [e, e, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, h1,
    Matrix.one_mulVec]

end J20Aux

theorem solution {D : ℕ} (μ : Fin D → ℝ) (hμ : Antitone μ) (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1)
    (α : ℝ) (hα : α ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ lam ∈ typicalSet μ α n, ∀ N : ℕ, 1 ≤ N → ∀ h : Matrix (Fin D) (Fin D) ℂ, h ∈ Matrix.unitaryGroup (Fin D) ℂ → h ∈ lAlg μ →
      (∀ k ≤ N, ∀ u : TensK μ lam k, InE μ lam u →
        cellPow lam h *ᵥ Vexc μ lam k u = Vexc μ lam k (hTens μ lam h u)) ∧
      (∀ ψ : FockE μ lam N, InFockE μ lam ψ →
        cellPow lam h *ᵥ Jtr μ lam N ψ = Jtr μ lam N (fun k => hTens μ lam h (ψ k))) ∧
      (∀ φ ψ : FockE μ lam N, InFockE μ lam φ → InFockE μ lam ψ →
        vinner (Jtr μ lam N (fun k => hTens μ lam h (φ k))) (Jtr μ lam N (fun k => hTens μ lam h (ψ k))) =
          vinner (Jtr μ lam N φ) (Jtr μ lam N ψ)) := by
  refine Filter.Eventually.of_forall ?_
  intro n lam _ N _ h hU hh
  have hu : hᴴ * h = 1 := by
    have := Unitary.star_mul_self_of_mem hU
    simpa [Matrix.star_eq_conjTranspose] using this
  have hV : ∀ (k : ℕ) (u : TensK μ lam k),
      cellPow lam h *ᵥ Vexc μ lam k u = Vexc μ lam k (hTens μ lam h u) :=
    fun k u => J20Aux.cellPow_Vexc h hh hu k u
  have hJ : ∀ ψ : FockE μ lam N,
      cellPow lam h *ᵥ Jtr μ lam N ψ = Jtr μ lam N (fun k => hTens μ lam h (ψ k)) := by
    intro ψ
    unfold Jtr
    rw [Matrix.mulVec_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact hV k (ψ k)
  refine ⟨fun k _ u _ => hV k u, fun ψ _ => hJ ψ, ?_⟩
  intro φ ψ _ _
  rw [← hJ φ, ← hJ ψ]
  exact J20Aux.vinner_cellPow h hu _ _
