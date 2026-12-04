-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.ClsTieOfTied_of_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:31:06.99811+00:00
-- url     : https://prove2.me/submissions/ea5b01eb-1495-48c6-bca9-fccc92ef44f3

import Definitions.hex_4c.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieP
import Definitions.hex_b2.hex_55.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieAll
import Theorems.hex_00.hex_f7.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_clsTie_of_frames

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution
    (hF : ∀ D : D7, Formalism.L2.Herm.FullTied D → ∀ u i, i ≤ D.R.m → FramesStep D u i)
    (hP : ∀ (D : D7) (X : Formalism.L2.Herm.FullTied D) u, FramesP X u) : ClassCompatibilityOfRowCompatibility :=
  fun D X u => clsTie_of_frames X u (fun i hi => hF D X u i hi) (hP D X u)
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
