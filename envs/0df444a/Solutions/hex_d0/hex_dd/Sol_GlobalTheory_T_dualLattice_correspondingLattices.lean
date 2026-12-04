-- Prove2me | solution 1 for GlobalTheory.T.dualLattice_correspondingLattices
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T16:09:40.889005+00:00
-- url     : https://prove2.me/submissions/f1460210-2f77-4bc0-9650-5c3157116b20

import Mathlib
import Definitions.hex_ee.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualLatticeCorrespondingLattices
import Mathlib
import Definitions.hex_9f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousComplEquivSymm
import Definitions.hex_53.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualLatticeCorrespondingLatticesStatement
import Theorems.hex_3c.hex_f2.Thm_GlobalTheory_PureMatch_Transport_dualLat_latCorr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
open scoped Pointwise
open GlobalTheory.SplitFlip GlobalTheory.FlipMatch GlobalTheory.FlipMatch.FieldTransport GlobalTheory.PureMatch.Transport
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {k k' : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [Field k'] [ValuativeRel k'] [TopologicalSpace k'] [IsNonarchimedeanLocalField k'] {j : k ≃+* k'} {D D₂ : Type} [Fintype D] [Fintype D₂], IsLocIso j → ∀ (cD : D₂ ≃ D) {Λ : Submodule 𝒪[k] (D → k)} {Λ₂ : Submodule 𝒪[k'] (D₂ → k')}, LatCorr j cD Λ Λ₂ → LatCorr j cD (dualLat Λ) (dualLat Λ₂) := by
  first | exact @GlobalTheory.PureMatch.Transport.dualLat_latCorr | exact GlobalTheory.PureMatch.Transport.dualLat_latCorr | (intros; apply GlobalTheory.PureMatch.Transport.dualLat_latCorr <;> assumption)
end _root_.GlobalTheory.T
