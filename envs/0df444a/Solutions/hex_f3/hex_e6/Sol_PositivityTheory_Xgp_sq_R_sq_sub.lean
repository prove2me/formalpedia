-- Prove2me | solution 1 for PositivityTheory.Xgp.sq_R.sq_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:01:38.310556+00:00
-- url     : https://prove2.me/submissions/ed59801c-9b89-403c-b34e-7343ae76f3fe

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_35.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntersectionVerticalPerturbationBoundStatement
import Definitions.hex_77.hex_48.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XSqDiag
import Definitions.hex_c1.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PRFormula
import Definitions.hex_0a.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PZeroSetNull
import Definitions.hex_15.hex_b0.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XSqR
import Theorems.hex_11.hex_a7.Thm_PositivityTheory_Xgp_sq_R_cons_eq_snoc
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_50.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_isSmoothHerm_tensor_0e83f230e265
import Theorems.hex_ac.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagRAux_I_snoc_triv_8bf95163c347
import Theorems.hex_61.hex_88.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagRAux_halfInvLine_h_of_pos_2cba2ddf9fad
import Theorems.hex_be.hex_22.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagRAux_isSmoothHerm_halfInvLine_52cbab56b65e
import Theorems.hex_b0.hex_68.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagRAux_isSmoothHerm_tensor_0936e44f2d46
import Theorems.hex_dd.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagRAux_smooth_cons_2fd13f6c2548
import Theorems.hex_44.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagRAux_smooth_snoc_c94dbaca1efc
import Theorems.hex_d9.hex_85.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagRAux_snoc_cons_comp_swap_455fd8fb2d41
import Theorems.hex_7c.hex_94.Thm_P2M_GroundTheory_Heights__Heights_Inter_IsPullHerm_tensor_388239f11d06
import Theorems.hex_c8.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isSmoothHerm_tensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.sq_R
open GroundTheory.Heights₂.Heights.Inter GroundTheory.Heights₂.Heights.Inter.DiagRAux
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace PositivityTheory.Xgp.sq_R
theorem _root_.solution {I : Ideal (MRing ι) → (n : ℕ) → (Fin n → HermLine ι) → ℝ} (hF : IsIntersectionFamily I)
    {P : Ideal (MRing ι)} {n : ℕ} {L : Fin n → HermLine ι} {X₀ X₁ : HermLine ι} (hW : IsArithVar P (n + 2))
    (hL : ∀ j, IsSmoothHerm (L j)) (hs0 : IsSmoothHerm X₀) (hs1 : IsSmoothHerm X₁) (c : K → ℤ)
    (hdeg : ∀ k, 2 * c k = -(X₀.a k + X₁.a k)) :
    I P (n + 2) (Fin.cons X₀ (Fin.cons X₀ L)) - I P (n + 2) (Fin.cons X₁ (Fin.cons X₁ L)) =
      -2 * (I P (n + 2) (Fin.snoc (Fin.cons X₀ L : Fin (n + 1) → HermLine ι) (halfInvLine X₀ X₁ c hdeg)) -
        I P (n + 2) (Fin.snoc (Fin.cons X₁ L : Fin (n + 1) → HermLine ι) (halfInvLine X₀ X₁ c hdeg))) := by
  set Q := X₀.tensor X₁ with hQ
  set LL := halfInvLine X₀ X₁ c hdeg with hLL
  have hsQ : IsSmoothHerm Q := DiagRAux.isSmoothHerm_tensor hs0 hs1
  have hsLL : IsSmoothHerm LL := isSmoothHerm_halfInvLine hs0 hs1 _ hdeg
  set T2 := Q.tensor (LL.tensor LL) with hT2
  have hsT2 : IsSmoothHerm T2 := DiagRAux.isSmoothHerm_tensor hsQ (DiagRAux.isSmoothHerm_tensor hsLL hsLL)
  have aT2 : T2.a = 0 := by
    funext k
    have := hdeg k
    simp only [hT2, hQ, hLL, HermLine.tensor, halfInvLine, Pi.add_apply, Pi.zero_apply]
    linarith
  have hT2h : ∀ z : (Σ k, ι k) → ℂ, (∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) → T2.h z = 1 := by
    intro z hz
    have hpos : 0 < X₀.h z * X₁.h z := mul_pos (X₀.pos z hz) (X₁.pos z hz)
    simp only [hT2, hQ, hLL, HermLine.tensor]
    rw [halfInvLine_h_of_pos _ _ _ _ z hz, ← Real.rpow_add hpos]
    norm_num
    rw [Real.rpow_neg_one]
    exact mul_inv_cancel₀ hpos.ne'
  set G : HermLine ι → HermLine ι → ℝ :=
    fun A B => I P (n + 2) (Fin.snoc (Fin.cons A L : Fin (n + 1) → HermLine ι) B) with hG
  have G_add : ∀ {A B C'}, IsSmoothHerm A → IsSmoothHerm B → IsSmoothHerm C' →
      G A (B.tensor C') = G A B + G A C' := fun hA hB hC =>
    hF.2.1 P (n + 1) _ _ _ hW (smooth_cons hA hL) hB hC
  have G_symm : ∀ {A B}, IsSmoothHerm A → IsSmoothHerm B → G A B = G B A := by
    intro A B hA hB
    have := hF.1 P (n + 2) (Fin.snoc (Fin.cons B L : Fin (n + 1) → HermLine ι) A)
      (Equiv.swap 0 (Fin.last (n + 1))) hW (smooth_snoc hA (smooth_cons hB hL))
    rw [snoc_cons_comp_swap] at this
    exact this
  have e6 : ∀ {M}, IsSmoothHerm M → G M X₀ + G M X₁ + G M LL + G M LL = 0 := by
    intro M hsM
    rw [← G_add hsM hs0 hs1, add_assoc, ← G_add hsM hsLL hsLL,
      ← G_add hsM hsQ (DiagRAux.isSmoothHerm_tensor hsLL hsLL)]
    exact I_snoc_triv hF hW (smooth_cons hsM hL) hsT2 aT2 fun z hz => hT2h z hz.1
  have e0 := e6 hs0
  have e1 := e6 hs1
  have e5 : G X₀ X₁ = G X₁ X₀ := G_symm hs0 hs1
  have r0 : I P (n + 2) (Fin.cons X₀ (Fin.cons X₀ L)) = G X₀ X₀ :=
    cons_eq_snoc hF hW (smooth_cons hs0 hL) hs0
  have r1 : I P (n + 2) (Fin.cons X₁ (Fin.cons X₁ L)) = G X₁ X₁ :=
    cons_eq_snoc hF hW (smooth_cons hs1 hL) hs1
  rw [r0, r1]
  show G X₀ X₀ - G X₁ X₁ = -2 * (G X₀ LL - G X₁ LL)
  linarith
end PositivityTheory.Xgp.sq_R
