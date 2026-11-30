-- Prove2me | Theorems.hex_29.hex_ce.Thm_LateralTheory_E_StalkOfAlgebra_stalk_of_smoothAt
-- name    : LateralTheory.E.StalkOfAlgebra.stalk_of_smoothAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:30:10.088306+00:00
-- url     : https://prove2.me/theorems/29cea4ed-cc2b-5dec-a338-30720782d603
-- title:
--   Stalk Of Algebra: stalk of smooth At
-- statement:
--   The Stalk Of Algebra construction uses the stalk of smooth At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafStalkOfAlgOf.lean#L8-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafStalkOfAlgOf.lean#L8-L18

import Definitions.hex_c4.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadSmooth1Of
import Definitions.hex_82.hex_e3.Def_Development_EtaleCohomology_EtaleSheaves_LeafStalkOfAlgOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.StalkOfAlgebra

theorem LateralTheory.E.StalkOfAlgebra.stalk_of_smoothAt {R A : CommRingCat.{0}} (φ : R ⟶ A) (p : PrimeSpectrum A)
    (h : letI := φ.hom.toAlgebra; Algebra.IsSmoothAt R p.asIdeal) :
    ((Spec.map φ).stalkMap p).hom.FormallySmooth := by sorry
