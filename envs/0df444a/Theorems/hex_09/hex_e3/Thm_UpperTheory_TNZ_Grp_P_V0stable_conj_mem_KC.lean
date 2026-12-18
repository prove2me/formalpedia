-- Prove2me | Theorems.hex_09.hex_e3.Thm_UpperTheory_TNZ_Grp_P_V0stable_conj_mem_KC
-- name    : UpperTheory.TNZ.Grp.P_V0stable.conj_mem_KC
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T10:52:45.732509+00:00
-- url     : https://prove2.me/theorems/09e388e3-ddd1-5eb9-ae6c-82301ccc0f17
-- title:
--   P V0stable: conj mem KC
-- statement:
--   The P V0stable construction uses the conj mem KC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/StepV0Stable.lean#L25-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/StepV0Stable.lean#L25-L53

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_15.hex_95.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_StepV0Stable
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
open UpperTheory UpperTheory.TNZ
open UpperTheory.TNZ.Grp
open UpperTheory.TNZ.Grp.P_V0stable
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem UpperTheory.TNZ.Grp.P_V0stable.conj_mem_KC {n r : ℕ} (g u : GL (Fin n) k) (hg : g ∈ KO k (Fin n)) (hu : u ∈ KC k n r) :
    g⁻¹ * u * g ∈ KC k n r := by sorry
