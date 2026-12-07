-- Prove2me | solution 1 for GlobalTheory.IsoCoord.piW_incV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:27:39.521309+00:00
-- url     : https://prove2.me/submissions/7c725084-fee2-44ad-b9b6-67ae73e4e3cb

import Mathlib
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarOIsAddHaar
import Definitions.hex_cb.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocIsoRefl
import Definitions.hex_4e.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitPlaceAdelicMatrixGivenComponents
import Definitions.hex_19.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetGramOfHermitianSelfDualLatticeSpace
import Definitions.hex_26.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalLiftSurjective
import Theorems.hex_97.hex_22.Thm_GlobalTheory_IsoCoord_piW_incl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.StdPairLoc
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
noncomputable section
open GlobalTheory GlobalTheory.IsoCoord
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.IsoCoord
theorem _root_.solution {v : Pl F} (τ : E →ₐ[F] Fv F v) {n : ℕ} (x : Fin n → E) :
    (fun i => piW τ (incV F x i)) = fun i => τ (x i) := funext fun i => piW_incl τ (x i)
end GlobalTheory.IsoCoord
