-- Prove2me | Theorems.hex_3f.hex_0f.Thm_LateralTheory_CohomologicalPurity_Thom_RepPt_hJ
-- name    : LateralTheory.CohomologicalPurity.Thom.RepPt.hJ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:55:54.514763+00:00
-- url     : https://prove2.me/theorems/3f0f0654-ba99-5dec-befc-74e96993f9d4
-- title:
--   Rep Pt: h J
-- statement:
--   The Rep Pt construction uses the h J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafRepPtPf.lean#L152-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafRepPtPf.lean#L152-L156

import Definitions.hex_db.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTailRep0OfVec
import Definitions.hex_88.hex_76.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRepPtPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom
open LateralTheory.CohomologicalPurity.Thom.RepPt

theorem LateralTheory.CohomologicalPurity.Thom.RepPt.hJ (d : ℕ) (R : Type) [CommRing R] :
    (Ideal.span (Set.range (MvPolynomial.X : Fin d → MvPolynomial (Fin d) R))).map Polynomial.C =
      Ideal.span (Set.range fun j => (Polynomial.C (MvPolynomial.X j) : Polynomial (MvPolynomial (Fin d) R))) := by sorry
