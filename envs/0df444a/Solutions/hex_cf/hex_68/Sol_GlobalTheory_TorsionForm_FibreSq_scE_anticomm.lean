-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FibreSq.scE_anticomm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:41:45.699204+00:00
-- url     : https://prove2.me/submissions/370018e3-5a80-42fd-bdf4-1e65854c95df

import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_83.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionContDiffOn
import Definitions.hex_0e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionSmul
import Definitions.hex_03.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionFibreGauge
import Theorems.hex_ba.hex_ff.Thm_GlobalTheory_TorsionForm_FibreSq_base_ne
import Theorems.hex_9a.hex_e5.Thm_GlobalTheory_TorsionForm_FibreSq_contr_wedge_of_ne
import Theorems.hex_6b.hex_cb.Thm_GlobalTheory_TorsionForm_FlatAcyc_wedge_wedge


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
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FibreSq
open GlobalTheory.TorsionForm
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
namespace GlobalTheory.TorsionForm.FibreSq
theorem _root_.solution (j : Idx n g) (k : Fin n × Bool × Bool) (w : Ext (n + n + g)) :
    scE n g j (scE n g (.inl k) w) = -scE n g (.inl k) (scE n g j w) := by
  obtain ⟨i, d, r⟩ := k
  rcases j with ⟨i', d', r'⟩ | ⟨a, r'⟩ | ⟨a, c, r'⟩
  · exact FlatAcyc.wedge_wedge _ _ _
  · exact FlatAcyc.wedge_wedge _ _ _
  · exact contr_wedge_of_ne (base_ne i d c) w
end GlobalTheory.TorsionForm.FibreSq
