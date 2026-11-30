-- Prove2me | Theorems.hex_17.hex_c3.Thm_P2M_Formalism_MainNotions_G_CountingStatementReduction_fock_nondeg__91990b11a513
-- name    : P2M_Formalism_MainNotions_G_CountingStatementReduction_fock_nondeg__91990b11a513
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:03:16.006055+00:00
-- url     : https://prove2.me/theorems/17c37728-035b-54c6-bc41-c49e984f2971
-- title:
--   P2 M Formalism Main Notions G Counting Statement Reduction fock nondeg  91990b11a513: P2 M Formalism Main Notions G Counting Statement Reduction fock nondeg  91990b11a513
-- statement:
--   The P2 M Formalism Main Notions G Counting Statement Reduction fock nondeg  91990b11a513 construction uses the P2 M Formalism Main Notions G Counting Statement Reduction fock nondeg  91990b11a513 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L1361-L1367
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L1361-L1367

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
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
variable {K : Type} [Field K] [CharZero K] {N r n : ℕ}
attribute [local semireducible] uS

theorem P2M_Formalism_MainNotions_G_CountingStatementReduction_fock_nondeg__91990b11a513 {σ : Type} (F : MvPolynomial σ K) (h : ∀ G, fockBilinear K σ F G = 0) : F = 0 := by sorry

alias «Formalism».«MainNotions».«G».«CountingStatementReduction».«fock_nondeg'» := P2M_Formalism_MainNotions_G_CountingStatementReduction_fock_nondeg__91990b11a513
