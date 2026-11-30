-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.InternalDirectSumCriteria.partsSum_iff_partsSumIn_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:07:13.744495+00:00
-- url     : https://prove2.me/submissions/25c08cad-492a-48c0-b897-91bd3798c643

import Mathlib
import Definitions.hex_d3.hex_78.Def_Formalism_LocalRingCardinality_Params
import Definitions.hex_32.hex_ce.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_InternalDirectSumOfParts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.InternalDirectSumCriteria
open Formalism.BasicNotions
universe u v
namespace GlobalTheory.IndefiniteRowSideFullHecke.InternalDirectSumCriteria
theorem _root_.solution (R : Ranks) {FT : Type u} (M : ℕ → Type v)
    [∀ j, AddCommGroup (M j)] [∀ j, Module ℂ (M j)] (part : ∀ j, FT → Submodule ℂ (M j)) :
    PartsSum R M part ↔ PartsSumIn R M (fun _ => ⊤) part := Iff.rfl
end GlobalTheory.IndefiniteRowSideFullHecke.InternalDirectSumCriteria
