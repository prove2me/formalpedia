-- Prove2me | Theorems.hex_00.hex_80.Thm_PositivityTheory_UnitarySelfGeneration_FrameHeightScaling_linSubst_smul
-- name    : PositivityTheory.UnitarySelfGeneration.FrameHeightScaling.linSubst_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:18:20.043592+00:00
-- url     : https://prove2.me/theorems/00802bd2-1e57-503a-86e0-ee70c3aea074
-- title:
--   Frame Height Scaling: lin Subst smul
-- statement:
--   The Frame Height Scaling construction uses the lin Subst smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/VuSelfA.lean#L13-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/VuSelfA.lean#L13-L25

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_83.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockSphereMeanEqOfFrameNormEq
import Definitions.hex_59.hex_5c.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_VuSelfA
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
open MvPolynomial NumberField MeasureTheory GlobalTheory.ChowHt GlobalTheory.HeightUnique ReciprocityTheory.MultiplicativeHeights
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.FrameHeightScaling

theorem PositivityTheory.UnitarySelfGeneration.FrameHeightScaling.linSubst_smul {B N δ : ℕ} (c : ℂ) (A : Matrix (Fin N) (Fin N) ℂ) {f : MvPolynomial (Fin B × Fin N) ℂ}
    (hf : IsMultiHomogeneous (fun _ => δ) f) : linSubst (c • A) f = C (c ^ (B * δ)) * linSubst A f := by sorry
