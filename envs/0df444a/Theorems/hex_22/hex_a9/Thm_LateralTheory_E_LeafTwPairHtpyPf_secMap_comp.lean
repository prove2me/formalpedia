-- Prove2me | Theorems.hex_22.hex_a9.Thm_LateralTheory_E_LeafTwPairHtpyPf_secMap_comp
-- name    : LateralTheory.E.LeafTwPairHtpyPf.secMap_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:38:56.465555+00:00
-- url     : https://prove2.me/theorems/22a90dbb-d221-58fe-ada1-5a99eac409ea
-- title:
--   Leaf Tw Pair Htpy Pf: sec Map comp
-- statement:
--   The Leaf Tw Pair Htpy Pf construction uses the sec Map comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwPairHtpyPf.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwPairHtpyPf.lean#L24-L25

import Definitions.hex_92.hex_f2.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairUniquePf
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_61.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairHtpyPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafTwPairHtpyPf

theorem LateralTheory.E.LeafTwPairHtpyPf.secMap_comp {R : Type} [CommRing R] {F G H : Shv R} (φ : F ⟶ G) (ψ : G ⟶ H) {U : Scheme.{0}} (x : Sec F U) :
    Sec.map (φ ≫ ψ) x = Sec.map ψ (Sec.map φ x) := by sorry
