-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.aeval_mem_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:44:44.352121+00:00
-- url     : https://prove2.me/submissions/3052ea6b-7f26-4bea-8ea5-89a2b1db395c

import Definitions.hex_ef.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_FtFockZeroLeft
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
import Definitions.hex_19.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_IoBlockSupported

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
variable {K : Type} [Field K] {σ : Type}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {τ : Type} (S : Subalgebra K (MvPolynomial σ K)) (f : τ → MvPolynomial σ K) (hf : ∀ v, f v ∈ S)
    (u : MvPolynomial τ K) : aeval f u ∈ S := by
  have h1 : aeval f u ∈ Algebra.adjoin K (Set.range f) := by
    rw [← MvPolynomial.aeval_range]
    exact AlgHom.mem_range_self _ u
  exact Algebra.adjoin_le (Set.range_subset_iff.mpr hf) h1
end Formalism.MainNotions.ColumnSystems.Pf
