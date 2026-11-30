-- Prove2me | Theorems.hex_33.hex_a4.Thm_LateralTheory_E_E4_CurveCut_CoverPf_LeafCover_of_three
-- name    : LateralTheory.E.E4.CurveCut.CoverPf.LeafCover_of_three
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:35:31.779131+00:00
-- url     : https://prove2.me/theorems/33a464d8-db53-59a0-af2c-cea933ddafa6
-- title:
--   Cover Pf: Leaf Cover of three
-- statement:
--   The Cover Pf construction uses the Leaf Cover of three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ProperLineCovers/CoverPf.lean#L182-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ProperLineCovers/CoverPf.lean#L182-L183

import Definitions.hex_06.hex_14.Def_Development_EtaleCohomology_EtaleSheaves_LeafCurveCut
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_a5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsNeZeroIsStandardSmoothOfRelativeDimension
import Definitions.hex_3e.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_ProperLineCovers_CoverPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.E4 LateralTheory.E.E4.CurveCut LateralTheory.E.E4.CurveCut.CoverPf
open LateralTheory.E.E4

theorem LateralTheory.E.E4.CurveCut.CoverPf.LeafCover_of_three (h2 : LeafTwoPts) (hA : LeafComplAffine) (hd : LeafDim1) : LeafCover := by sorry
