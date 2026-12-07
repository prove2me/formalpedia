-- Prove2me | Theorems.hex_16.hex_24.Thm_UpperTheory_Gal_crystallineComparison_Br_trBc
-- name    : UpperTheory.Gal.crystallineComparison.Br.trBc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:27:19.318987+00:00
-- url     : https://prove2.me/theorems/16248f2f-bb4c-5dd6-89c2-105b97ccec5f
-- title:
--   Br: tr Bc
-- statement:
--   The Br construction uses the tr Bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/BrauerTraceSplitting/BcSplits.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/BrauerTraceSplitting/BcSplits.lean#L13-L18

import Definitions.hex_e2.hex_07.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_HeckeCl
import Definitions.hex_29.hex_9c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PBcSplits
import Definitions.hex_7f.hex_d2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PSplitsBasic
import Definitions.hex_65.hex_af.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PSplitsPts
import Definitions.hex_d0.hex_c7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PPtsOfSplits
import Definitions.hex_43.hex_35.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PIsoPts
import Definitions.hex_f3.hex_6b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_BrauerTraceSplitting_BcSplits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.GalV UpperTheory.Gal.G3

theorem UpperTheory.Gal.crystallineComparison.Br.trBc :
    UpperTheory.Gal.crystallineComparison.Br.TrBc := by sorry
