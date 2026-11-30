-- Prove2me | Theorems.hex_44.hex_09.Thm_Formalism_MainNotions_G_CountingStatementReduction_segChain_deg_le
-- name    : Formalism.MainNotions.G.CountingStatementReduction.segChain_deg_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:31:24.59252+00:00
-- url     : https://prove2.me/theorems/4409057f-0244-5e8e-a406-6358c72a17ff
-- title:
--   Counting Statement Reduction: seg Chain deg le
-- statement:
--   The Counting Statement Reduction construction uses the seg Chain deg le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L1586-L1616
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L1586-L1616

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
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial Finset
variable {s r p : ℕ} (S : SegData s) (aTop : Fin s → ℕ) (b : SegBlock s r)
attribute [local semireducible] uS

theorem Formalism.MainNotions.G.CountingStatementReduction.segChain_deg_le (hK : Kept p r S aTop b) (hp : 1 ≤ p) (hE0 : 0 ≤ S.E0) (hLa0 : 0 ≤ S.La)
    (hLa : S.La / ((r : ℝ) + 1) + 4 / (p : ℝ) ^ 2 ≤ 1) (A B : ℝ) (hB : ∀ i, (S.bTop i : ℝ) ≤ B)
    (hBp : (S.bPlus : ℝ) ≤ B) (hA : ∀ i, (aTop i : ℝ) ≤ A) (ha : (S.a : ℝ) ≤ A) (x : Fin (2 * s + 1)) :
    ((segChain p S aTop b).deg x : ℝ) ≤ A + s * B + 2 * A * s + B := by sorry
