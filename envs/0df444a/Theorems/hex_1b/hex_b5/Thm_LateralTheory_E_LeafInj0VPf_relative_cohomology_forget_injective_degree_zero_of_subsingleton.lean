-- Prove2me | Theorems.hex_1b.hex_b5.Thm_LateralTheory_E_LeafInj0VPf_relative_cohomology_forget_injective_degree_zero_of_subsingleton
-- name    : LateralTheory.E.LeafInj0VPf.relative_cohomology_forget_injective_degree_zero_of_subsingleton
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:56:39.247179+00:00
-- url     : https://prove2.me/theorems/1bb5f030-ed90-5783-a223-a694f23c2446
-- title:
--   Leaf Inj0 VPf: relative cohomology forget injective degree zero of subsingleton
-- statement:
--   The Leaf Inj0 VPf construction uses the relative cohomology forget injective degree zero of subsingleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RelativeCohomologyForgetInjectiveDegreeZeroOfSub.lean#L27-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RelativeCohomologyForgetInjectiveDegreeZeroOfSub.lean#L27-L67

import Definitions.hex_7c.hex_81.Def_Development_EtaleCohomology_EtaleSheaves_LeafInj0Of
import Definitions.hex_ec.hex_52.Def_Development_EtaleCohomology_EtaleSheaves_RelativeCohomologyForgetInjectiveDegreeZeroOfSub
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafInj0VPf
open CochainComplex CochainComplex.HomComplex
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.LeafInj0Pf

theorem LateralTheory.E.LeafInj0VPf.relative_cohomology_forget_injective_degree_zero_of_subsingleton (R : Type) [CommRing R] (F : Shv R) {U E : Spc} (f : U ⟶ E)
    (hU : Subsingleton (H R U F (-1))) (y : Hrel R f F 0) (hy : fgt R f F 0 y = 0) : y = 0 := by sorry
