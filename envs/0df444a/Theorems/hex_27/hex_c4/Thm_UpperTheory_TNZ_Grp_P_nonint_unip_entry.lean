-- Prove2me | Theorems.hex_27.hex_c4.Thm_UpperTheory_TNZ_Grp_P_nonint_unip_entry
-- name    : UpperTheory.TNZ.Grp.P_nonint.unip_entry
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T10:36:55.413051+00:00
-- url     : https://prove2.me/theorems/27c42528-9c13-538f-8bdb-4179b395a6d3
-- title:
--   P nonint: unip entry
-- statement:
--   The P nonint construction uses the unip entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PNonint.lean#L31-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PNonint.lean#L31-L59

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_67.hex_83.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PNonint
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
open UpperTheory.TNZ.Grp.P_nonint

theorem UpperTheory.TNZ.Grp.P_nonint.unip_entry {n : ℕ} (G : Grp k n) {Y : GL (Fin n) k} (hY : Y ∈ unipRad k G.e) (i j : Fin n) :
    (G.bl j < G.bl i → (Y : Matrix (Fin n) (Fin n) k) i j = 0) ∧
      (G.bl i = G.bl j → (Y : Matrix (Fin n) (Fin n) k) i j = if i = j then 1 else 0) := by sorry
