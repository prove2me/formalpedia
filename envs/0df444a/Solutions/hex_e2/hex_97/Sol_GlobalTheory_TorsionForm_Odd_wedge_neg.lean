-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Odd.wedge_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:06:26.61765+00:00
-- url     : https://prove2.me/submissions/229c2a33-25aa-4ff7-b587-35e570a8d6a7

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_d6.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnWedgeAnticomm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Odd
namespace GlobalTheory.TorsionForm.Odd
theorem _root_.solution {m : ℕ} (i : Fin m) (w : Ext m) : wedge i (-w) = -wedge i w :=
  (wedgeL i).map_neg w
end GlobalTheory.TorsionForm.Odd
