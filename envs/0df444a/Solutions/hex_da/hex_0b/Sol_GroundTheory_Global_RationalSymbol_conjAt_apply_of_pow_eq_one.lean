-- Prove2me | solution 1 for GroundTheory.Global.RationalSymbol.conjAt_apply_of_pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:52:06.05991+00:00
-- url     : https://prove2.me/submissions/6abafbaf-be29-4ef7-b2f1-b7360a84b54c

import Mathlib
import Definitions.hex_29.hex_71.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalLocal
import Definitions.hex_68.hex_85.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeIdeleNormLeKerIdeleSymbol
import Definitions.hex_b0.hex_64.Def_GroundTheory_GlobalFields_IdeleGroups_Rational
import Definitions.hex_22.hex_49.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalDiagonal
import Theorems.hex_0a.hex_33.Thm_GroundTheory_Global_conjAt_of_isReal
import Theorems.hex_1b.hex_92.Thm_GroundTheory_Global_isConj_conjAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup
noncomputable section
open GroundTheory.Global.RationalSymbol
attribute [local instance] galCommGroup
variable {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
namespace GroundTheory.Global.RationalSymbol
theorem _root_.solution (w : InfinitePlace L) {ζ : L} {n : ℕ} (hn : n ≠ 0)
    (hζ : ζ ^ n = 1) : conjAt ℚ w ζ = ζ⁻¹ := by
  have hc : ComplexEmbedding.IsConj w.embedding (conjAt ℚ w) := by
    by_cases hw : w.IsReal
    · rw [conjAt_of_isReal hw]
      exact ComplexEmbedding.isConj_one_iff.2 (InfinitePlace.isReal_iff.1 hw)
    · exact isConj_conjAt (InfinitePlace.isRamified_iff.2
        ⟨InfinitePlace.not_isReal_iff_isComplex.1 hw, RationalIdeles.isReal_infinitePlace _⟩)
  apply w.embedding.injective
  rw [hc.eq, map_inv₀, ← starRingEnd_apply, ← Complex.inv_eq_conj]
  exact Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hζ, map_one]) hn
end GroundTheory.Global.RationalSymbol
