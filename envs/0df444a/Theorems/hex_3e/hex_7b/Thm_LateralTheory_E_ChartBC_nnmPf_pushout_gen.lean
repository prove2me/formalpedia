-- Prove2me | Theorems.hex_3e.hex_7b.Thm_LateralTheory_E_ChartBC_nnmPf_pushout_gen
-- name    : LateralTheory.E.ChartBC_nnmPf.pushout_gen
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:29:28.847123+00:00
-- url     : https://prove2.me/theorems/3e7bdf0f-c8ce-540d-906b-8ecc0a64ed44
-- title:
--   Chart BC nnm Pf: pushout gen
-- statement:
--   The Chart BC nnm Pf construction uses the pushout gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartBCNnmPf.lean#L15-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartBCNnmPf.lean#L15-L31

import Definitions.hex_60.hex_fa.Def_Development_EtaleCohomology_EtaleSheaves_ProjectiveLineTwoAffineChartsPolynomialGenerated
import Definitions.hex_88.hex_0a.Def_Development_EtaleCohomology_EtaleSheaves_ChartBCNnmPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.GeometricData LateralTheory.E.ProjectiveLineCharts₂
open LateralTheory LateralTheory.E LateralTheory.E.ChartBC_nnmPf

theorem LateralTheory.E.ChartBC_nnmPf.pushout_gen {Z X Y P : CommRingCat.{0}} {f : Z ⟶ X} {g : Z ⟶ Y} {i : X ⟶ P} {j : Y ⟶ P}
    (h : IsPushout f g i j) (R : Subring P) (hi : ∀ x, i x ∈ R) (hj : ∀ y, j y ∈ R) (p : P) : p ∈ R := by sorry
