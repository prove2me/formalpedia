-- Prove2me | Theorems.hex_2f.hex_93.Thm_ssc_d1_assigned_slots
-- name    : ssc_d1_assigned_slots
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:09.119292+00:00
-- url     : https://prove2.me/theorems/2f93b17c-9784-5f42-8288-340e17683380
-- title:
--   The explicit same-class index yields the prescribed numeric slots
-- statement:
--   Ranking an edge within its label class, splitting the index into a copy and an oriented slot, and reading its numeric bits is an injective placement. At each coordinate its row and column labels are exactly the original ones.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, computed placement. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_ed.hex_95.Def_SscGreedySchedule

theorem ssc_d1_assigned_slots {n a H : ℕ} (pos : 0<H) (labels : Fin n → Ssc.D1.Labels a 64)
    (capacity : ∀ c, (Finset.univ.filter (fun e => labels e=c)).card≤H*2^a) :
    let place := Ssc.D1.assignedSlot pos labels
    Function.Injective place ∧ ∀ i e,
      Ssc.D1.tileGroups (fun key : Fin H × Ssc.D1.Labels a 64 => key.2 i) (Ssc.D1.tileAt place i.val e)=labels e i := by sorry
