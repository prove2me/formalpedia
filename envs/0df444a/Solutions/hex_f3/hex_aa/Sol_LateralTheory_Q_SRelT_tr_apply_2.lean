-- Prove2me | solution 2 for LateralTheory.Q.SRelT.tr_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:38:46.636486+00:00
-- url     : https://prove2.me/submissions/ae558555-3cba-44fe-aff4-1a0fb4c57681

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_4a.hex_42.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SZcTPf
import Definitions.hex_7e.hex_5f.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SChainPf
import Definitions.hex_35.hex_84.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SRelTPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.Q LateralTheory.Q.SRelT
open UpperTheory.V.ZK
open CategoryTheory Limits groupHomology
variable (k : Type) [CommRing k] {G : Type} [Group G] {q : ℕ} [NeZero q] (p : G →* Multiplicative (ZMod q))
theorem solution (g : G) (F : ZMod q → k) (j : ZMod q) : tr k p g F j = F (j + Multiplicative.toAdd (p g)) := by 
  rfl
