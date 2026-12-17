-- Prove2me | Theorems.hex_46.hex_cd.Thm_GlobalTheory_FlagFibre_sp_id
-- name    : GlobalTheory.FlagFibre.sp_id
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:30:00.019603+00:00
-- url     : https://prove2.me/theorems/46cdf93c-5292-59d4-92af-57874f783192
-- title:
--   Flag Fibre: sp id
-- statement:
--   The Flag Fibre construction uses the sp id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagSpaceComponentCarriesEveryFrameFlag.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagSpaceComponentCarriesEveryFrameFlag.lean#L21-L22

import Mathlib
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_f9.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAlgClosedTranscendentalSpecialisingEverywhStatement
import Definitions.hex_a8.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGenericFrameTranscendentalSpecialisingTwoStatement
import Definitions.hex_ce.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFlagComponentPointLiftValuationRingStatement
import Definitions.hex_dc.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarriedFramesSpecialiseFlagComponentLocalRingStatement
import Definitions.hex_26.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagSpaceComponentCarriesEveryFrameFlag
import Theorems.hex_a9.hex_03.Thm_GlobalTheory_FibreEmbed_sp_id
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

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
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
open GlobalTheory GlobalTheory.FlagFibre

theorem GlobalTheory.FlagFibre.sp_id (A : Type) [CommRing A] : spMap (RingHom.id A) = 𝟙 _ := by sorry
