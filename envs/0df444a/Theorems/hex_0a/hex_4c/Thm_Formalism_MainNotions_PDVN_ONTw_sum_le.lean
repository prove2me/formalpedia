-- Prove2me | Theorems.hex_0a.hex_4c.Thm_Formalism_MainNotions_PDVN_ONTw_sum_le
-- name    : Formalism.MainNotions.PDVN.ONTw.sum_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:07:37.498125+00:00
-- url     : https://prove2.me/theorems/0a4ccc37-3c93-5e98-a5f5-36f839976fc7
-- title:
--   ONTw: sum le
-- statement:
--   The ONTw construction uses the sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/FamilyThetaDenominatorValues.lean#L417-L427
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/FamilyThetaDenominatorValues.lean#L417-L427

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_a9.hex_8f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsIdealDenominator
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocsCoverTw
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_76.hex_69.Def_Formalism_SharpRestriction_Divisibility_CartierLocalBounds
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.PDVN
variable (D : Formalism.BasicNotions.D7)
attribute [instance] PtTie.acgHA PtTie.modHA PtTie.acgLA PtTie.modLA
variable {D}

theorem Formalism.MainNotions.PDVN.ONTw.sum_le {L : SizeData₂ D} {C : ℝ} (h : ONTw D L C) (T : Finset D.what₂.places.Pl)
    (hT : ∀ w ∈ T, D.what₂.muAt w ≠ D.what₂.mu0) :
    ∑ w ∈ T, SizeData₂.lwP w * DV.ur D w (onL D L (D.what₂.muAt w) w) ≤ onBound D L C := by sorry
