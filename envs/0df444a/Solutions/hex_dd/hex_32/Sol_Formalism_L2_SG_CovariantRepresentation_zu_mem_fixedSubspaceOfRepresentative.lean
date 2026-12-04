-- Prove2me | solution 1 for Formalism.L2.SG.CovariantRepresentation.zu_mem_fixedSubspaceOfRepresentative
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:52:13.461153+00:00
-- url     : https://prove2.me/submissions/f01ade4d-25a9-45c3-a906-cc5016f9f3f2

import Mathlib
import Definitions.hex_42.hex_3c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_KppOffCOfSteps
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_67.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CovariantRepresentation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.KappaOffDiagonal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.CovariantRepresentation
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {u u' : D.what₂.Word} {Λ Λ' : Submodule (𝓞 D.host.E) (VS D).V}
namespace Formalism.L2.SG.CovariantRepresentation
theorem _root_.solution (q : GCar X u u' (X.Fu u) (X.Fu u') Λ Λ') : X.zu u ∈ fixedSubspaceOfRepresentative X q := by
  unfold fixedSubspaceOfRepresentative FlagG.Xplus
  refine Submodule.mem_sup_left (Submodule.mem_sup_right ?_)
  show X.zu u ∈ Submodule.span D.host.E {(X.Fu u).z}
  rw [X.flagZVector u]
  exact Submodule.mem_span_singleton_self _
end Formalism.L2.SG.CovariantRepresentation
