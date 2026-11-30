-- Prove2me | Theorems.hex_3b.hex_2c.Thm_Formalism_MainNotions_BridgeLemma_std_cut
-- name    : Formalism.MainNotions.BridgeLemma.std_cut
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:00:58.853797+00:00
-- url     : https://prove2.me/theorems/3b2c610a-cd16-56ec-8f4f-50e62a1830a3
-- title:
--   Bridge Lemma: std cut
-- statement:
--   The Bridge Lemma construction uses the std cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/StandardHypothesesOfScaleHyp.lean#L222-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/StandardHypothesesOfScaleHyp.lean#L222-L237

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_4c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_StandardHypothesesOfScaleHyp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Bridge Formalism.QuantumDeterminants
variable {D : D7} {large₂ : SizeData₂ D} {C' Cl Cg cb Cu cT CT C0 : ℝ}

theorem Formalism.MainNotions.BridgeLemma.std_cut {k : ℕ} (u u' : Fin k → ℝ) (i : Fin k) (V De : ℝ)
    (h : (u i = V ∧ u' i = V - De) ∨ (u i = V - De ∧ u' i = V)) (hD : 4 ≤ De) :
    IsCutS u u' (Set.Icc (-V + 2) (-V + De - 2)) := by sorry
