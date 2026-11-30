-- Prove2me | Theorems.hex_22.hex_51.Thm_LateralTheory_E_LeafSHSievePf_LeafSHSieve_of
-- name    : LateralTheory.E.LeafSHSievePf.LeafSHSieve_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:07:37.424144+00:00
-- url     : https://prove2.me/theorems/2251f487-0cb4-50d2-bd5d-9b626971346b
-- title:
--   Leaf SHSieve Pf: Leaf SHSieve of
-- statement:
--   The Leaf SHSieve Pf construction uses the Leaf SHSieve of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSHSievePf.lean#L9-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSHSievePf.lean#L9-L27

import Definitions.hex_30.hex_09.Def_Development_EtaleCohomology_EtaleSheaves_LeafClosedSH0Of
import Definitions.hex_4f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveRestrictPointsOfEtaleOfHenselian
import Definitions.hex_85.hex_6d.Def_Development_EtaleCohomology_EtaleSheaves_LeafSHSievePf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafSHSievePf

theorem LateralTheory.E.LeafSHSievePf.LeafSHSieve_of : LateralTheory.E.LeafClosedSH0Pf.LeafSHSieve := by sorry
