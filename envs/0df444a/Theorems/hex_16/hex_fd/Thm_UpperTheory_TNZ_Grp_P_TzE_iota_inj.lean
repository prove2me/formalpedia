-- Prove2me | Theorems.hex_16.hex_fd.Thm_UpperTheory_TNZ_Grp_P_TzE_iota_inj
-- name    : UpperTheory.TNZ.Grp.P_TzE.iota_inj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T09:50:22.127427+00:00
-- url     : https://prove2.me/theorems/16fd587a-b4a3-5911-b483-fdd168519e37
-- title:
--   P Tz E: iota inj
-- statement:
--   The P Tz E construction uses the iota inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/IsClosedUnipRad.lean#L351-L361
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/IsClosedUnipRad.lean#L351-L361

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_4f.hex_22.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_IsClosedUnipRad
import Theorems.hex_4a.hex_4a.Thm_GlobalTheory_MemLoc_FitsEx_iota_inj
import Theorems.hex_18.hex_57.Thm_GlobalTheory_UT_TxVal_iota_inj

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

theorem UpperTheory.TNZ.Grp.P_TzE.iota_inj (H : Hyp G) (ϖ : kˣ) (m : ℕ) : Function.Injective (iota H ϖ m) := by sorry
