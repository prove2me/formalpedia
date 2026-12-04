-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.HermitianBlockSpans.spanLt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T14:45:33.054926+00:00
-- url     : https://prove2.me/submissions/8f0d004b-1252-49c7-a9b7-86d52b706090

import Mathlib
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_75.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HermitianBlockSpans
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.HermitianBlockSpans
open Formalism.L2.SG.HidaSetting
variable {n : ℕ} (ε : Fin n → Bool)
variable {r : ℕ}
namespace Formalism.L2.SG.RealObj.HermitianBlockSpans
theorem _root_.solution (e : Fin r → Fin n → ℂ) {a : ℕ} (ha : a ≤ r) :
    spanLt e a = Submodule.span ℂ (Set.range fun c : Fin a => e (Fin.castLE ha c)) := by
  unfold spanLt
  congr 1
  ext v
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨⟨b.1, hb⟩, rfl⟩
  · rintro ⟨c, rfl⟩
    exact ⟨Fin.castLE ha c, c.2, rfl⟩
end Formalism.L2.SG.RealObj.HermitianBlockSpans
