-- Prove2me | Theorems.hex_40.hex_0f.Thm_GlobalTheory_MatHaar_inc_mul
-- name    : GlobalTheory.MatHaar.inc_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:55:21.696762+00:00
-- url     : https://prove2.me/theorems/400fdc3e-7712-5979-bdf0-c5c0c97a57dd
-- title:
--   Mat Haar: inc mul
-- statement:
--   The Mat Haar construction uses the inc mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MatGroupHaarUniqueFiniteCompactOpenPos.lean#L91-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MatGroupHaarUniqueFiniteCompactOpenPos.lean#L91-L91

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_9f.hex_ed.Def_Formalism_PeriodIntegrals_QuotSetU
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.MatHaar
open PI Topology
variable {m : ℕ}
variable {G : Set (Mx m)} {hG : IsMatGroup G}

theorem GlobalTheory.MatHaar.inc_mul (a b : Grp G hG) : inc (a * b) = lmulQ (Matrix.of (inc a)) (inc b) := by sorry
