-- Prove2me | Theorems.hex_46.hex_c0.Thm_LateralTheory_E_LeafProjModelPfImm_leafQProjImm
-- name    : LateralTheory.E.LeafProjModelPfImm.leafQProjImm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:02:32.914526+00:00
-- url     : https://prove2.me/theorems/46c08839-fcb7-53ca-9785-9d300064b65f
-- title:
--   Leaf Proj Model Pf Imm: leaf QProj Imm
-- statement:
--   The Leaf Proj Model Pf Imm construction uses the leaf QProj Imm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafProjModelPfImm.lean#L43-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafProjModelPfImm.lean#L43-L70

import Definitions.hex_b3.hex_ef.Def_Development_EtaleCohomology_EtaleSheaves_LeafProjModelPf
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_53.hex_e2.Def_Development_EtaleCohomology_EtaleSheaves_LeafProjModelPfImm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG)
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs
open LateralTheory LateralTheory.E LateralTheory.E.LeafProjModelPfImm

theorem LateralTheory.E.LeafProjModelPfImm.leafQProjImm : LateralTheory.E.LeafProjModelPf.LeafQProjImm := by sorry
