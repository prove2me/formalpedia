-- Prove2me | solution 1 for Ad3P.CuspidalityAtInfinity.sph_transl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T01:54:56.508105+00:00
-- url     : https://prove2.me/submissions/2d42bc1b-ea55-4e5e-927c-2979473b0d2b

import Definitions.hex_67.hex_96.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_CyclicCharacterEigen_PropEG
import Definitions.hex_01.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_PCuspSSDB
import Definitions.hex_ca.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_CoeSmEqSymm
import Definitions.hex_8d.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_SphZero
import Definitions.hex_9e.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_SphDict
import Definitions.hex_b6.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_MemIffLocal
import Definitions.hex_a6.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_PsiLoc
import Definitions.hex_04.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_HolRep
import Definitions.hex_98.hex_16.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CentralCharacters_QdetMemAdjSub
import Definitions.hex_03.hex_4f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_CyclicCharacterEigen_FinsumOfIntegral
import Theorems.hex_e8.hex_96.Thm_Ad3P_CuspidalityAtInfinity_isLoc_locGL
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_ec.hex_32.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hinv
import Theorems.hex_fa.hex_cf.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hinv
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_83.hex_44.Thm_GlobalTheory_Per_ExactMult_map_mul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_35.hex_8f.Thm_GroundTheory_Automorphic_Reduction_finAt_mul
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial UpperTheory.V UpperTheory.V.Af Matrix
open Ad3P Ad3P.CuspidalityAtInfinity
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic
namespace Ad3P.CuspidalityAtInfinity
theorem _root_.solution (D : Ad3.Dat) (w : Ad3.Pl) (W : Ad3.G3 → ℂ) (hs : Ad3.SphAt D w W) (g : Ad3.G3) :
    ∃ (g1 : Ad3.G3) (x1 : GL (Fin 3) (Ad3.Qv w)), ∀ y : GL (Fin 3) (Ad3.Qv w),
      W (g * GlobalTheory.CuspRep.finGL ℚ 3 (GlobalTheory.CuspRep.locGL ℚ 3 w y)) =
        W g1 * Ad3.sphW (localAdelicChar ℚ w) (D.ν w) (x1 * y) := by
  set x0 := Reduction.finAt w g
  set e : Ad3.G3 := GlobalTheory.CuspRep.finGL ℚ 3 (GlobalTheory.CuspRep.locGL ℚ 3 w x0)
  have he : Reduction.finAt w e = x0 := (isLoc_locGL w x0).1
  have hinv : Reduction.finAt w e⁻¹ = x0⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← he, ← Reduction.finAt_mul, mul_inv_cancel, Reduction.finAt_one]
  refine ⟨g * e⁻¹, x0, fun y => ?_⟩
  have h1 : Reduction.finAt w (g * e⁻¹) = 1 := by
    rw [Reduction.finAt_mul, hinv, mul_inv_cancel]
  have h2 : g * GlobalTheory.CuspRep.finGL ℚ 3 (GlobalTheory.CuspRep.locGL ℚ 3 w y) =
      g * e⁻¹ * GlobalTheory.CuspRep.finGL ℚ 3 (GlobalTheory.CuspRep.locGL ℚ 3 w (x0 * y)) := by
    rw [map_mul, map_mul, mul_assoc, inv_mul_cancel_left]
  rw [h2]
  exact hs _ h1 _ _ (isLoc_locGL w (x0 * y))
end Ad3P.CuspidalityAtInfinity
