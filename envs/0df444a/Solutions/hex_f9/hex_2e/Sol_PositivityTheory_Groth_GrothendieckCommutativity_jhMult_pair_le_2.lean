-- Prove2me | solution 2 for PositivityTheory.Groth.GrothendieckCommutativity.jhMult_pair_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:20:41.116485+00:00
-- url     : https://prove2.me/submissions/f2c07c2e-60e7-4a33-b7c0-63149348eed1

import Mathlib
import Definitions.hex_9e.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_ProdList
import Definitions.hex_fe.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmoothContragredientIrreducibleAndReflexive
import Definitions.hex_f3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitarisableOfSquareIntegrable
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_63.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandKazhdanContragredientStatement
import Definitions.hex_8e.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLanglandsOfIrreducibleAdmissibleStatement
import Definitions.hex_51.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductTransposeInverseDualReverseStatement
import Definitions.hex_ba.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientProductIrreducibleStatement
import Definitions.hex_fe.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualClassInvolutiveStatement
import Definitions.hex_72.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProductHasFiniteLengthGLStatement
import Definitions.hex_8f.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BernsteinZelevinskyFiniteness
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_5c.hex_04.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_ClassProductIrreducibleCast
import Theorems.hex_9c.hex_40.Thm_PositivityTheory_Groth_GrothendieckCommutativity_jhMult_le_comp
import Theorems.hex_0b.hex_04.Thm_PositivityTheory_Groth_GrothendieckCommutativity_jhMult_le_contra
import Theorems.hex_19.hex_cc.Thm_PositivityTheory_Groth_GrothendieckCommutativity_prodIrr_congr
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_d5.hex_4c.Thm_GlobalTheory_GLp_Supp_InInd_irr
import Theorems.hex_dd.hex_67.Thm_GlobalTheory_LocGL_isSmooth_prodIrr
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_14.hex_2e.Thm_GlobalTheory_SmGL_jhMult_congr_left
import Theorems.hex_37.hex_92.Thm_GlobalTheory_SqIntUnit_compactOpen_basis
import Theorems.hex_b2.hex_ed.Thm_GlobalTheory_T_contragredient_product_irreducible
import Theorems.hex_a6.hex_f9.Thm_GlobalTheory_T_dual_class_involutive
import Theorems.hex_03.hex_2e.Thm_GlobalTheory_T_gelfand_kazhdan_contragredient
import Theorems.hex_b7.hex_5a.Thm_GlobalTheory_T_local_langlands_of_irreducible_admissible
import Theorems.hex_5d.hex_d6.Thm_GlobalTheory_T_product_transpose_inverse_dual_reverse
import Theorems.hex_b4.hex_e6.Thm_GlobalTheory_ThetaLiftGL_compactOpen_basis
import Theorems.hex_58.hex_db.Thm_PositivityTheory_Tls2_BZGL_irreducibleAdmissibleGL_top
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos
set_option synthInstance.maxHeartbeats 400000
open PositivityTheory PositivityTheory.Groth PositivityTheory.Groth.GrothendieckCommutativity
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
set_option maxHeartbeats 1000000
namespace PositivityTheory.Groth.GrothendieckCommutativity
theorem _root_.solution (x y : IrrGL k) {N : ℕ} (h1 : ∑ a, (![x, y] a).1 = N) (h2 : ∑ a, (![y, x] a).1 = N)
    (σ : IrrRep (GL (Fin N) k)) : jhMult σ.ρ (prodIrr ![x, y] h1) ≤ jhMult σ.ρ (prodIrr ![y, x] h2) := by
  have hA := PositivityTheory.Tls2.BZGL.irreducibleAdmissibleGL_top
  have hGK : GKLocal k := GlobalTheory.T.local_langlands_of_irreducible_admissible hA
  obtain ⟨hd', ⟨E1⟩⟩ := GlobalTheory.T.product_transpose_inverse_dual_reverse hA hGK ![x, y] h1
  obtain ⟨hd'', ⟨E2⟩⟩ := GlobalTheory.T.contragredient_product_irreducible hA (fun a => dualCl (![x, y] (Fin.rev a))) hd'
  have hz : (fun a => dualCl (dualCl (![x, y] (Fin.rev a)))) = ![y, x] := by
    funext a
    fin_cases a
    · exact GlobalTheory.T.dual_class_involutive hA y
    · exact GlobalTheory.T.dual_class_involutive hA x
  obtain ⟨E3⟩ := prodIrr_congr hz hd'' h2
  obtain ⟨G1⟩ := GlobalTheory.T.gelfand_kazhdan_contragredient hGK N σ.ρ σ.smooth σ.irr
  have hG := GlobalTheory.SqIntUnit.compactOpen_basis k N
  have hσa : IsAdmissible σ.ρ := hA k N _ σ.ρ σ.smooth σ.irr
  calc jhMult σ.ρ (prodIrr ![x, y] h1)
      ≤ jhMult (σ.ρ.comp (thetaW k N)) ((prodIrr ![x, y] h1).comp (thetaW k N)) := jhMult_le_comp _ _ _
    _ = jhMult (contra σ.ρ) (prodIrr (fun a => dualCl (![x, y] (Fin.rev a))) hd') := by
        rw [jhMult_congr_left G1, jhMult_congr_right _ E1]
    _ ≤ jhMult (contra (contra σ.ρ)) (contra (prodIrr (fun a => dualCl (![x, y] (Fin.rev a))) hd')) :=
        jhMult_le_contra hG (isSmooth_prodIrr _ _) _
    _ = jhMult σ.ρ (prodIrr ![y, x] h2) := by
        rw [← jhMult_congr_left (GlobalTheory.ContraRefl.evEquiv hG hσa), jhMult_congr_right _ E2,
          jhMult_congr_right _ E3]
end PositivityTheory.Groth.GrothendieckCommutativity
