-- Prove2me | Theorems.hex_44.hex_32.Thm_Formalism_MainNotions_G_CountingStatementReduction_resEv_const
-- name    : Formalism.MainNotions.G.CountingStatementReduction.resEv_const
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:32:06.47152+00:00
-- url     : https://prove2.me/theorems/44320f0d-b679-522c-a49c-51742dbbb5ca
-- title:
--   Counting Statement Reduction: res Ev const
-- statement:
--   The Counting Statement Reduction construction uses the res Ev const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L715-L732
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L715-L732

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
open MvPolynomial Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
variable {O : Type} [CommRing O] {A : Type} [CommRing A] [Algebra O A] {r : ℕ}
attribute [local semireducible] uS

theorem Formalism.MainNotions.G.CountingStatementReduction.resEv_const (g : Matrix (Fin (r + 1)) (Fin (r + 1)) A)
    (hg : IsUnit (aeval (fun x : Fin (r + 1) × Fin (r + 1) => g x.1 x.2) (genMat O (r + 1)).det))
    (F : MvPolynomial (Fin (r + 1)) (GLCoord O (r + 1))) :
    resEv (fun j => (X j : MvPolynomial (Fin (r + 1)) A)) (g.map (cAlg O A (Fin (r + 1)))) (mapC_unit _ g hg) F =
      MvPolynomial.map (evalG (R := O) g hg) F := by sorry
