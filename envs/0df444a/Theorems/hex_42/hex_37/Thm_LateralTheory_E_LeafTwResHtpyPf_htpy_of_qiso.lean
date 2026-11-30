-- Prove2me | Theorems.hex_42.hex_37.Thm_LateralTheory_E_LeafTwResHtpyPf_htpy_of_qiso
-- name    : LateralTheory.E.LeafTwResHtpyPf.htpy_of_qiso
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:50:46.248298+00:00
-- url     : https://prove2.me/theorems/4237078c-b571-513a-adf5-4c9e42ffcc94
-- title:
--   Leaf Tw Res Htpy Pf: htpy of qiso
-- statement:
--   The Leaf Tw Res Htpy Pf construction uses the htpy of qiso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwResHtpyPf.lean#L12-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwResHtpyPf.lean#L12-L26

import Definitions.hex_61.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairHtpyPf
import Definitions.hex_7c.hex_b7.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwResHtpyPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafTwResHtpyPf

theorem LateralTheory.E.LeafTwResHtpyPf.htpy_of_qiso {C : Type*} [Category C] [Abelian C] {K L I : CochainComplex C ℤ}
    (f : K ⟶ L) [QuasiIso f] [I.IsKInjective] (u u' : L ⟶ I) (h : f ≫ u = f ≫ u') :
    Nonempty (Homotopy u u') := by sorry
