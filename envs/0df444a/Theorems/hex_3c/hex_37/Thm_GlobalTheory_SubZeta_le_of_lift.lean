-- Prove2me | Theorems.hex_3c.hex_37.Thm_GlobalTheory_SubZeta_le_of_lift
-- name    : GlobalTheory.SubZeta.le_of_lift
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:04:20.921457+00:00
-- url     : https://prove2.me/theorems/3c37ba6f-8f86-48a7-b97b-501c33b7c26c
-- title:
--   Sub Zeta: le of lift
-- statement:
--   The Sub Zeta construction uses the le of lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumSublatticeIndexRpowLeSolomon.lean#L121-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumSublatticeIndexRpowLeSolomon.lean#L121-L147

import Mathlib
import Definitions.hex_8d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumSublatticeIndexRpowLeSolomon
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.SubZeta
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem GlobalTheory.SubZeta.le_of_lift {r : ℕ} (M1 M2 : Submodule O (Fin (r+1) → O)) (g : O)
    (hI : M1.map (headL r) ≤ Ideal.span {g}) (hc : M1.comap (consL r) ≤ M2.comap (consL r))
    (w1 w2 : Fin (r+1) → O) (hw1 : w1 ∈ M1) (hw2 : w2 ∈ M2) (h1 : w1 0 = g) (h2 : w2 0 = g)
    (hd : Fin.tail w1 - Fin.tail w2 ∈ M2.comap (consL r)) : M1 ≤ M2 := by sorry
