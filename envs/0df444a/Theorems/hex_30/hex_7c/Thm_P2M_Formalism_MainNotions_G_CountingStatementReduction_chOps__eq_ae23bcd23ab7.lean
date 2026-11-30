-- Prove2me | Theorems.hex_30.hex_7c.Thm_P2M_Formalism_MainNotions_G_CountingStatementReduction_chOps__eq_ae23bcd23ab7
-- name    : P2M_Formalism_MainNotions_G_CountingStatementReduction_chOps__eq_ae23bcd23ab7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:03:13.610357+00:00
-- url     : https://prove2.me/theorems/307c10b7-cb59-5bcd-9bc9-c109f143df15
-- title:
--   P2 M Formalism Main Notions G Counting Statement Reduction ch Ops  eq ae23bcd23ab7: P2 M Formalism Main Notions G Counting Statement Reduction ch Ops  eq ae23bcd23ab7
-- statement:
--   The P2 M Formalism Main Notions G Counting Statement Reduction ch Ops  eq ae23bcd23ab7 construction uses the P2 M Formalism Main Notions G Counting Statement Reduction ch Ops  eq ae23bcd23ab7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L1022-L1024
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L1022-L1024

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G MvPolynomial
attribute [local semireducible] uS

theorem P2M_Formalism_MainNotions_G_CountingStatementReduction_chOps__eq_ae23bcd23ab7 {K : Type} [Field K] {N r : ℕ} (LL : ChainLetters N) (j : ℕ) :
    chOps' (R := K) (r := r) LL j =
      subOps K (⟨LL.vec⟩ : Letters (Fin N)) {i : Fin N | (i : ℕ) < j} (Fin.castLE (Nat.sub_le r 1)) := by sorry

alias «Formalism».«MainNotions».«G».«CountingStatementReduction».«chOps'_eq» := P2M_Formalism_MainNotions_G_CountingStatementReduction_chOps__eq_ae23bcd23ab7
