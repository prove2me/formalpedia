-- Prove2me | Theorems.hex_27.hex_9a.Thm_Formalism_MainNotions_G_CountingStatementReduction_Kflat_num
-- name    : Formalism.MainNotions.G.CountingStatementReduction.Kflat_num
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:32:38.367128+00:00
-- url     : https://prove2.me/theorems/279a7c06-65f7-50c4-8146-cca3a7dce87a
-- title:
--   Counting Statement Reduction: Kflat num
-- statement:
--   The Counting Statement Reduction construction uses the Kflat num property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L3472-L3527
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L3472-L3527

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
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Finset
variable (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst)
variable {C0 CE1 CE2 X}
attribute [local semireducible] uS

theorem Formalism.MainNotions.G.CountingStatementReduction.Kflat_num (A k Y La b' xa pp Yb N : ℝ) (r s : ℕ) (hkr : k = (r : ℝ) + 1) (hY : 1 ≤ Y)
    (hpk : k ^ 2 * Y ^ 2 ≤ pp) (hN : 1 ≤ N) (hLa0 : 0 ≤ La) (hb' : 0 < b') (hYb1 : 1 ≤ Yb)
    (hLak : 2 * Yb * N * La < k) (hA : 0 < A) (hpa : pp < A / b') (hxa0 : 0 ≤ xa) (hxa : xa ≤ 2 * (La * b' / k))
    (hs : (s : ℝ) ≤ Y) :
    ((((⌊A + A / (k * Y) + xa⌋₊ : ℕ) : ℝ) / A) ^ r) ^ s ≤ Real.exp 3 := by sorry
