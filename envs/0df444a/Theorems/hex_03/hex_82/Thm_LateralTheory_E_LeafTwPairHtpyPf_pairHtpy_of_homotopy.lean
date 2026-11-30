-- Prove2me | Theorems.hex_03.hex_82.Thm_LateralTheory_E_LeafTwPairHtpyPf_pairHtpy_of_homotopy
-- name    : LateralTheory.E.LeafTwPairHtpyPf.pairHtpy_of_homotopy
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:38:47.296112+00:00
-- url     : https://prove2.me/theorems/03827ab9-92d3-5beb-a5d2-32c1e9521f73
-- title:
--   Leaf Tw Pair Htpy Pf: pair Htpy of homotopy
-- statement:
--   The Leaf Tw Pair Htpy Pf construction uses the pair Htpy of homotopy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwPairHtpyPf.lean#L44-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwPairHtpyPf.lean#L44-L68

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

theorem LateralTheory.E.LeafTwPairHtpyPf.pairHtpy_of_homotopy {R : Type} [CommRing R] {I J T K : Cx R} (τ : Pair I J T) (μ μ' : Pair I J K) (u u' : T ⟶ K)
    (hu : τ.Compat μ (𝟙 I) (𝟙 J) u) (hu' : τ.Compat μ' (𝟙 I) (𝟙 J) u') (H : Homotopy u u') :
    LateralTheory.E.LeafTwPairUniquePf.PairHtpy μ μ' := by sorry
