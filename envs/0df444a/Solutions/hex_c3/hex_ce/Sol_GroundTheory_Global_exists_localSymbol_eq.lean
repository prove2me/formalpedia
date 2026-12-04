-- Prove2me | solution 1 for GroundTheory.Global.exists_localSymbol_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:13:54.813485+00:00
-- url     : https://prove2.me/submissions/f5b61b74-165c-48e8-b8c9-436058837f9f

import Mathlib
import Definitions.hex_99.hex_21.Def_GroundTheory_GlobalFields_NormResidueSymbol_FunctorialFinite
import Definitions.hex_8b.hex_f5.Def_GroundTheory_GlobalFields_GlobalReciprocity_LocalSurjective
import Theorems.hex_f4.hex_d4.Thm_GroundTheory_Global_normResidueSymbol_surjective
import Theorems.hex_03.hex_25.Thm_GroundTheory_Global_localSymbol_eq_symbolAt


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
open IsDedekindDomain NumberField SemiLocal AdeleBaseChange IdeleGroup
open scoped Pointwise
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {L : Type*} [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)] (v : HeightOneSpectrum (𝓞 K))
namespace GroundTheory.Global
theorem _root_.solution (w : PlacesOver L v) {τ : L ≃ₐ[K] L}
    (hτ : τ ∈ MulAction.stabilizer (L ≃ₐ[K] L) w.1.asIdeal) :
    ∃ x : (v.adicCompletion K)ˣ, localSymbol L v x = τ := by
  obtain ⟨x, hx⟩ := normResidueSymbol_surjective (decompositionMulEquiv v w.1 ⟨τ, hτ⟩)
  refine ⟨x, ?_⟩
  rw [localSymbol_eq_symbolAt L v w]
  change (((decompositionMulEquiv v w.1).symm
    (normResidueSymbol (v.adicCompletion K) (w.1.adicCompletion L) x)) : L ≃ₐ[K] L) = τ
  rw [hx, MulEquiv.symm_apply_apply]
end GroundTheory.Global
