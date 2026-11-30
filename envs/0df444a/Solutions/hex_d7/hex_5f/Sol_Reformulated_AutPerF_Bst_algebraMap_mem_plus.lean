-- Prove2me | solution 1 for Reformulated.AutPerF.Bst.algebraMap_mem_plus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:11:21.383299+00:00
-- url     : https://prove2.me/submissions/10b5fa7d-d355-47bc-8ef3-6f132f905140

import Mathlib
import Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action
import Definitions.hex_b5.hex_2e.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Topology

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal
open Reformulated Reformulated.AutPerF
universe u v
variable (p : ℕ) [Fact p.Prime]
variable (R : Type u) [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
variable {p R}
open Reformulated.AutPerF.Bst
namespace Reformulated.AutPerF.Bst
theorem _root_.solution (x : BcrisPlus p R) :
    algebraMap (Bcris p R) (Bst p R) (algebraMap _ _ x) ∈ plus p R :=
  Subring.subset_closure (Or.inl ⟨x, rfl⟩)
end Reformulated.AutPerF.Bst
