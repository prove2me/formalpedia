-- Prove2me | solution 1 for GlobalTheory.T.one_parameter_skew_hermitian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:41:50.133697+00:00
-- url     : https://prove2.me/submissions/f90db197-7f75-4ab2-8f11-e4c839d2b9f5

import Mathlib
import Definitions.hex_4b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneParameterSkewHermitian
import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_00.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneParameterSkewHermitianStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_e1.hex_ec.Thm_GlobalTheory_ThK_OneParamLie_lie_of_archMat_eq_exp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
    IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (w : InfinitePlace F) (τ : EmbOver E w)
    (Z : Matrix (Fin n) (Fin n) ℂ) (y : ℝ → GArch σ J w),
    (∀ t : ℝ, GlobalTheory.Orb.archMat σ J τ (y t) = NormedSpace.exp (t • Z)) →
    Z.conjTranspose * J.map τ.1 + J.map τ.1 * Z = 0 := by
  first | exact @GlobalTheory.ThK.OneParamLie.lie_of_archMat_eq_exp | exact GlobalTheory.ThK.OneParamLie.lie_of_archMat_eq_exp | (intros; apply GlobalTheory.ThK.OneParamLie.lie_of_archMat_eq_exp <;> assumption)
end _root_.GlobalTheory.T
