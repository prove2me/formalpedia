-- Prove2me | solution 1 for GlobalTheory.AwayFr.congAt_ratA_of_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:43:32.928379+00:00
-- url     : https://prove2.me/submissions/5ac84b92-04e5-47e4-a919-de92c82dceb0

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_1e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FirstCoupledKernelEquivariantCosets
import Definitions.hex_97.hex_76.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntAtAdeleMulOfPlaceComponentEqZeroStatement
import Definitions.hex_a9.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicMatrixCongruentOneAtPrimeInvOfPosDepthStatement
import Definitions.hex_ca.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicMatrixCongruentOneAtPrimeMulOfBothStatement
import Definitions.hex_c3.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RationalMatrixEntriesCongruentOneOfAdelicCongrueStatement
import Definitions.hex_90.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ResidueCardColumnFieldPrimeToHostPrimeEqStatement
import Definitions.hex_22.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartPointsFramesCongrAwayFromBadPrimes
import Theorems.hex_89.hex_6a.Thm_GlobalTheory_AwayFr_congAt_of_prV_eq
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_bc.hex_a9.Thm_Formalism_L2_Th1_A_Plus_map_inv
import Theorems.hex_78.hex_c1.Thm_GlobalTheory_T_adelicMatrixCongruentOneAtPrime_inv_of_pos_depth
import Theorems.hex_c9.hex_da.Thm_GlobalTheory_T_adelicMatrixCongruentOneAtPrime_mul_of_both


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV Formalism.UG
noncomputable section
open GlobalTheory GlobalTheory.AwayFr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ}
namespace GlobalTheory.AwayFr
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (Q : HeightOneSpectrum (𝓞 E)) (hv : Formalism.L2.Col.IsOver v Q) (n : ℕ)
    (hn : 1 ≤ n) (y y₁ : GL (Fin N) (TensorProduct F E (FiniteAdeleRing (𝓞 F) F))) (g g₁ : GL (Fin N) E)
    (h : Formalism.UG.bc (Formalism.UG.prV (E := E) v) y₁ = Formalism.UG.bc (Formalism.UG.prV (E := E) v) y)
    (hg : GlobalTheory.TwU.NearAt Q n y g) (hg₁ : GlobalTheory.TwU.NearAt Q n y₁ g₁) :
    GlobalTheory.TwU.CongAt Q n (GlobalTheory.TwU.ratA F (g⁻¹ * g₁)) := by
  have e : GlobalTheory.TwU.ratA F (g⁻¹ * g₁) = (y⁻¹ * GlobalTheory.TwU.ratA F g)⁻¹ * ((y⁻¹ * y₁) * (y₁⁻¹ * GlobalTheory.TwU.ratA F g₁)) := by
    rw [map_mul, map_inv]; group
  rw [e]
  exact GlobalTheory.T.adelicMatrixCongruentOneAtPrime_mul_of_both F E Q n N _ _ (GlobalTheory.T.adelicMatrixCongruentOneAtPrime_inv_of_pos_depth F E Q n N _ hn hg) (GlobalTheory.T.adelicMatrixCongruentOneAtPrime_mul_of_both F E Q n N _ _ (congAt_of_prV_eq v Q hv n y y₁ h) hg₁)
end GlobalTheory.AwayFr
