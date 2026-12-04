-- Prove2me | Theorems.hex_18.hex_8e.Thm_LateralTheory_E_LeafProjModelPfImm_fnOn_top_eq_base
-- name    : LateralTheory.E.LeafProjModelPfImm.fnOn_top_eq_base
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:01:48.408034+00:00
-- url     : https://prove2.me/theorems/188e6ba3-193b-5355-bd62-289850ca2f85
-- title:
--   Leaf Proj Model Pf Imm: fn On top eq base
-- statement:
--   The Leaf Proj Model Pf Imm construction uses the fn On top eq base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafProjModelPfImm.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafProjModelPfImm.lean#L11-L16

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

theorem LateralTheory.E.LeafProjModelPfImm.fnOn_top_eq_base {k A : Type} [CommRing k] [CommRing A] (c : k →+* A) (r : k) :
    (baseRingHom (spMap c) ⊤).hom r = fnOn ⊤ (c r) := by sorry
