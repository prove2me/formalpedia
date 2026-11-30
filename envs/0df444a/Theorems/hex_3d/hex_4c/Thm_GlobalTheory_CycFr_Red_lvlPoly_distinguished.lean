-- Prove2me | Theorems.hex_3d.hex_4c.Thm_GlobalTheory_CycFr_Red_lvlPoly_distinguished
-- name    : GlobalTheory.CycFr.Red.lvlPoly_distinguished
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:22:38.877811+00:00
-- url     : https://prove2.me/theorems/3d4caede-270a-4403-896d-f43ee55f5824
-- title:
--   Red: lvl Poly distinguished
-- statement:
--   The Red construction uses the lvl Poly distinguished property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LvlPolyDistinguished.lean#L47-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LvlPolyDistinguished.lean#L47-L61

import Mathlib
import Definitions.hex_a5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBin
import Definitions.hex_4f.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdSubOfDvdSubX
import Definitions.hex_e5.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LvlPolyDistinguished
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.CycFr
open GlobalTheory GlobalTheory.CycFr GlobalTheory.CycFr.Red
variable {l : ℕ} {R S : Type} [CommRing R] [CommRing S]

theorem GlobalTheory.CycFr.Red.lvlPoly_distinguished [hl : Fact l.Prime] [IsLocalRing R] (h : ¬ IsUnit (l : R)) (k : ℕ) :
    (lvlPoly l R k).IsDistinguishedAt (IsLocalRing.maximalIdeal R) := by sorry
