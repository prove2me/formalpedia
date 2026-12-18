-- Prove2me | solution 1 for UpperTheory.TNZ.Grp.P_TzE.iota_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T11:34:24.383987+00:00
-- url     : https://prove2.me/submissions/899d0361-53cb-4776-a62a-0ee7f1b37662

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_4f.hex_22.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_IsClosedUnipRad
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open UpperTheory.TNZ.Grp.P_TzE
variable {n : ℕ} (G : Grp k n)
variable {G}
namespace UpperTheory.TNZ.Grp.P_TzE
theorem _root_.solution (H : Hyp G) (ϖ : kˣ) (m : ℕ) (u : ↥G.NO) :
    iota H ϖ m (QuotientGroup.mk u) = QuotientGroup.mk (Subgroup.inclusion (NO_le H) u) := rfl
end UpperTheory.TNZ.Grp.P_TzE
