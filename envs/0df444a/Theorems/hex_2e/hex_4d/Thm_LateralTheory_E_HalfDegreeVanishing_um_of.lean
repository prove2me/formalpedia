-- Prove2me | Theorems.hex_2e.hex_4d.Thm_LateralTheory_E_HalfDegreeVanishing_um_of
-- name    : LateralTheory.E.HalfDegreeVanishing.um_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:53:21.332954+00:00
-- url     : https://prove2.me/theorems/2e4dc386-90b0-5b57-91e7-01d24f1c57f0
-- title:
--   Half Degree Vanishing: um of
-- statement:
--   The Half Degree Vanishing construction uses the um of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/HalfDegreeVanishing/SecondBlockUnimodularLocusInclusionMono.lean#L39-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/HalfDegreeVanishing/SecondBlockUnimodularLocusInclusionMono.lean#L39-L45

import Definitions.hex_10.hex_14.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeomPf
import Definitions.hex_5a.hex_ab.Def_Development_EtaleCohomology_EtaleSheaves_HalfDegreeVanishing_SecondBlockUnimodularLocusInclusionMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.D2 LateralTheory.E.LeafGeomPf
open LateralTheory LateralTheory.E LateralTheory.E.HalfDegreeVanishing
variable {E : Spc} {a b : ℕ} (V : E ⟶ ofCat (glCat a)) (W : E ⟶ ofCat (glCat b))

theorem LateralTheory.E.HalfDegreeVanishing.um_of {A : Type} [CommRing A] {m : ℕ} (w w' : Fin m → A) (M : Matrix (Fin m) (Fin m) A) (h : w = M.mulVec w')
    (hw : Ideal.span (Set.range w) = ⊤) : Ideal.span (Set.range w') = ⊤ := by sorry
