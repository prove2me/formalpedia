-- Prove2me | solution 1 for PositivityTheory.ThKF.A.archimedean_evaluation_vector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:46:22.511691+00:00
-- url     : https://prove2.me/submissions/cc70eeec-473b-45e6-a342-ac9a9c975f60

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_06.hex_a7.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanConj
import Definitions.hex_7b.hex_85.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_NonemptyCoord
import Definitions.hex_7d.hex_e9.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ArchimedeanEvaluationVector
import Theorems.hex_e6.hex_96.Thm_PositivityTheory_ThKF_A_eInf_smul_of_at
import Theorems.hex_c1.hex_60.Thm_PositivityTheory_ThKF_W_mixedSpaceVecPair_archimedeanPart_idempotent_smul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF PositivityTheory.ThKF.A
open scoped TensorProduct NNReal ENNReal Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Real RealInnerProductSpace Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKF.W GlobalTheory.HeisSchA GlobalTheory.RealWeil
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
namespace PositivityTheory.ThKF.A
theorem _root_.solution (M : Model σ X W) {u} (hu : At (evI F) u) : mixedSpaceVecPairAsAdeles F (vec M u) = M.co.e u := by
  have := mixedSpaceVecPair_archimedeanPart_idempotent_smul (M.co.e u)
  rw [← map_smul, eInf_smul_of_at hu] at this
  exact this
end PositivityTheory.ThKF.A
