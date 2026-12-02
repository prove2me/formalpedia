-- Prove2me | Theorems.hex_25.hex_21.Thm_LateralTheory_E_EtAffNbhdPf_EtAffNbhd_of
-- name    : LateralTheory.E.EtAffNbhdPf.EtAffNbhd_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T09:43:09.760409+00:00
-- url     : https://prove2.me/theorems/2521b1a5-aaad-5f3f-b8e1-8104b2e9b082
-- title:
--   Et Aff Nbhd Pf: Et Aff Nbhd of
-- statement:
--   The Et Aff Nbhd Pf construction uses the Et Aff Nbhd of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtAffNbhdPf.lean#L9-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtAffNbhdPf.lean#L9-L31

import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Definitions.hex_d7.hex_9f.Def_Development_EtaleCohomology_EtaleSheaves_SHSectionPf
import Definitions.hex_6b.hex_04.Def_Development_EtaleCohomology_EtaleSheaves_EtAffNbhdPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open LateralTheory LateralTheory.E LateralTheory.E.EtAffNbhdPf

theorem LateralTheory.E.EtAffNbhdPf.EtAffNbhd_of : LateralTheory.E.SHSectionPf.EtAffNbhd := by sorry
