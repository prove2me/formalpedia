-- Prove2me | solution 1 for GlobalTheory.PairStep.isLogEqn_changeForm_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T20:40:26.147064+00:00
-- url     : https://prove2.me/submissions/4d17720e-6f5e-4774-b99f-165558e14763

import Mathlib
import Definitions.hex_12.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentreAtOfIsAt
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_88.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalEquationEffectiveQCartierDivisor
import Definitions.hex_bf.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLogCanonicalLocalEquationAddSmulDivisor
import Definitions.hex_af.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLogCanonicalEquationChangeFormPerturbedDivisor
import Theorems.hex_c8.hex_79.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_nsmul
import Theorems.hex_81.hex_c1.Thm_GlobalTheory_Cartier_CartierDiv_isEqn_principal
import Theorems.hex_6c.hex_f1.Thm_GlobalTheory_ChowHt_IsChowFormCycle_nsmul
import Theorems.hex_3a.hex_67.Thm_GlobalTheory_Discrepancy_DivOver_IsAt_ord_eq
import Theorems.hex_91.hex_8f.Thm_GlobalTheory_Discrepancy_DivOver_formOrd_smul
import Theorems.hex_fd.hex_8d.Thm_GlobalTheory_FieldPair_Place_formOrd_smul
import Theorems.hex_e6.hex_f2.Thm_GlobalTheory_FieldPair_Place_ord_mul
import Theorems.hex_65.hex_81.Thm_GlobalTheory_PairStep_divOver_ord_zpow
import Theorems.hex_47.hex_26.Thm_GlobalTheory_PairStep_isLogEqn_add_smul
import Theorems.hex_97.hex_31.Thm_GlobalTheory_ProjVar_Var_nef_add
import Theorems.hex_ee.hex_70.Thm_GlobalTheory_ProjVar_Var_nef_nsmul
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.QCoh GlobalTheory.Discrepancy GlobalTheory.PairStep GlobalTheory.FieldPair
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PairStep
namespace GlobalTheory.PairStep
theorem _root_.solution : ∀ (X : Scheme.{0}) [IsIntegral X] [IsLocallyNoetherian X] (p : X ⟶ Sp ℂ) [LocallyOfFiniteType p] (n : ℕ),
    topologicalKrullDim X = n → ∀ (Δ D : X → ℚ) (η η' : RatForms p n) (x : X) (m mD l : ℕ)
    (gG fD g a F : X.functionFieldˣ) (A : CartierDiv X) (δ t : ℚ), η' ≠ 0 → η = (F : X.functionField) • η' →
    0 < m → 0 < mD → IsLogEqn p Δ η x m gG →
    (∀ z, z ⤳ x → ∀ E : DivOver p, E.IsAt z → D z = (E.ord fD : ℚ) / mD) → A.IsEqn x a →
    ∃ (m₂ : ℕ) (g₂ : X.functionFieldˣ), 0 < m₂ ∧
      IsLogEqn p (Δ + (1 - δ) • D + t • qWeil (CartierDiv.principal g + l • A) 1) η' x m₂ g₂ ∧
      ∀ E : DivOver p, discrep E η' m₂ g₂ = E.formOrd η' + E.ord F - E.ord gG / m
        - (1 - δ) * (E.ord fD / mD) - t * E.ord (g * a ^ l) := by
  intro X _ _ p _ n hn Δ D η η' x m mD l gG fD g a F A δ t hη' hηF hm hmD hg hD hA
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'

  set gG' : X.functionFieldˣ := gG * F ^ (-(m : ℤ)) with hgG'
  have hord (E : DivOver p) : (E.ord gG' : ℚ) = E.ord gG - m * E.ord F := by
    rw [hgG', E.ord_mul, divOver_ord_zpow]
    push_cast
    ring
  have h1 : IsLogEqn p Δ η' x m gG' := by
    intro z hz E hE
    have e := hg z hz E hE
    rw [hηF, E.formOrd_smul hn hη' F] at e
    rw [hord, ← e]
    push_cast
    ring
  have hd1 (E : DivOver p) : discrep E η' m gG' = E.formOrd η' + E.ord F - E.ord gG / m := by
    rw [discrep, hord]
    field_simp
    ring

  obtain ⟨m₁, g₁, hm₁, h2, hd2⟩ := isLogEqn_add_smul X p n Δ D η' x m mD gG' fD (1 - δ) hm hmD h1 hD

  have hB : (CartierDiv.principal g + l • A).IsEqn x (g * a ^ l) :=
    (CartierDiv.isEqn_principal g x).add (hA.nsmul l)
  obtain ⟨V, hxV, hV⟩ := hB.exists_nhds
  have hD' : ∀ z, z ⤳ x → ∀ E : DivOver p, E.IsAt z →
      qWeil (CartierDiv.principal g + l • A) 1 z = (E.ord (g * a ^ l) : ℚ) / (1 : ℕ) := by
    intro z hz E hE
    rw [qWeil, (hV z (hz.mem_open V.isOpen hxV)).mult_eq, ← hE.ord_eq]
  obtain ⟨m₂, g₂, hm₂, h3, hd3⟩ := isLogEqn_add_smul X p n (Δ + (1 - δ) • D)
    (qWeil (CartierDiv.principal g + l • A) 1) η' x m₁ 1 g₁ (g * a ^ l) t hm₁ Nat.one_pos h2 hD'
  refine ⟨m₂, g₂, hm₂, h3, fun E => ?_⟩
  rw [hd3, hd2, hd1]
  push_cast
  ring
end GlobalTheory.PairStep
