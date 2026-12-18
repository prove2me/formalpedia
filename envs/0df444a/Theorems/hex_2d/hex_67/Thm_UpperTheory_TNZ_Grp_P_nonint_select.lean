-- Prove2me | Theorems.hex_2d.hex_67.Thm_UpperTheory_TNZ_Grp_P_nonint_select
-- name    : UpperTheory.TNZ.Grp.P_nonint.select
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T09:53:04.18879+00:00
-- url     : https://prove2.me/theorems/2d672aa4-36ee-5c50-81de-eda93b50d08a
-- title:
--   P nonint: select
-- statement:
--   The P nonint construction uses the select property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PNonint.lean#L78-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PNonint.lean#L78-L137

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_67.hex_83.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PNonint
import Theorems.hex_9c.hex_a2.Thm_Formalism_BehrendSets_Final_select
import Theorems.hex_4c.hex_6b.Thm_Formalism_BehrendSets_select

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

theorem UpperTheory.TNZ.Grp.P_nonint.select {n : ℕ} (G : Grp k n) {Y : GL (Fin n) k} (hY : Y ∈ unipRad k G.e)
    (hbig : ∃ i j, 1 < valuation k ((Y : Matrix (Fin n) (Fin n) k) i j)) :
    ∃ p q, G.bl p < G.bl q ∧
      (∀ i, valuation k ((Y : Matrix (Fin n) (Fin n) k) p i) ≤ valuation k ((Y : Matrix (Fin n) (Fin n) k) p q)) ∧
      (∀ i, valuation k ((Y : Matrix (Fin n) (Fin n) k) i q) ≤ valuation k ((Y : Matrix (Fin n) (Fin n) k) p q)) ∧
      (∀ i, G.bl i < G.bl q →
        valuation k ((Y : Matrix (Fin n) (Fin n) k) p i) < valuation k ((Y : Matrix (Fin n) (Fin n) k) p q)) ∧
      (∀ i, G.bl p < G.bl i →
        valuation k ((Y : Matrix (Fin n) (Fin n) k) i q) < valuation k ((Y : Matrix (Fin n) (Fin n) k) p q)) := by sorry
