-- Prove2me | solution 1 for GlobalTheory.KFinVec.range_le_kIsotypic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:55:56.648575+00:00
-- url     : https://prove2.me/submissions/1ad09946-93d2-48eb-b4f0-08717c96f888

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_0c.hex_31.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedType
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_61.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsKStableOnKFiniteVectors
import Definitions.hex_d8.hex_14.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsIrrKSubOfIsKTypeOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism.REAL (Jm Kset inG)
open Formalism.MainNotions.S (IsURepOn IsIrredOn IsKFin IsKStableOn IsKTypeOf IsDS lowKSub UJset)
open Formalism.L2.Theta (SmoothVec dRep)
open GlobalTheory GlobalTheory.KFinVec
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace GlobalTheory.KFinVec
theorem _root_.solution {ε : Fin n → Bool} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {S : Submodule ℂ H}
    {T : S →ₗ[ℂ] H} (hT : IsKMapFrom ε σ S T) : LinearMap.range T ≤ kIsotypic ε σ S :=
  le_iSup (fun T : {T : S →ₗ[ℂ] H // IsKMapFrom ε σ S T} => LinearMap.range T.1) ⟨T, hT⟩
end GlobalTheory.KFinVec
