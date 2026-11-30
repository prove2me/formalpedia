-- Prove2me | Theorems.hex_16.hex_70.Thm_LateralTheory_E_LeafMVVanishPf_mvSpc
-- name    : LateralTheory.E.LeafMVVanishPf.mvSpc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:57:32.811516+00:00
-- url     : https://prove2.me/theorems/16701ba4-32e5-5dea-a90c-be2a5d41807c
-- title:
--   Leaf MVVanish Pf: mv Spc
-- statement:
--   The Leaf MVVanish Pf construction uses the mv Spc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafMVVanishPf.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafMVVanishPf.lean#L15-L16

import Definitions.hex_24.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafAffCoverVanishPf
import Definitions.hex_b4.hex_02.Def_Development_EtaleCohomology_EtaleSheaves_MVSpcPf
import Definitions.hex_34.hex_5f.Def_Development_EtaleCohomology_EtaleSheaves_LeafOneHighPf
import Definitions.hex_d3.hex_d1.Def_Development_EtaleCohomology_TateTwists_EtaleSheafSectionsGlueOfForgetIsSheaf
import Definitions.hex_c2.hex_e7.Def_Development_EtaleCohomology_TateTwists_EtaleSheafSectionLocallyIffOfPresheafFacts
import Definitions.hex_17.hex_35.Def_Development_EtaleCohomology_TateTwists_EtaleLocalPropertyBasicClosureProperties
import Definitions.hex_99.hex_f0.Def_Development_EtaleCohomology_TateTwists_EtaleFreeSheafHomUniversalPropertyHolds
import Definitions.hex_cd.hex_6f.Def_Development_EtaleCohomology_TateTwists_EtaleMayerVietorisShortExactSequenceFreeOfCompon
import Definitions.hex_d1.hex_a6.Def_Development_EtaleCohomology_EtaleSheaves_LeafMVVanishPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafMVVanishPf

theorem LateralTheory.E.LeafMVVanishPf.mvSpc : LateralTheory.E.MVPf.MVSpc := by sorry
