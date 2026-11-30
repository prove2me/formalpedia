-- Prove2me | solution 1 for GlobalTheory.SlopeGal.exists_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:21:03.415733+00:00
-- url     : https://prove2.me/submissions/e3f0a11d-bf99-4c57-8aaa-6835c0616cfb

import Mathlib
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_cd.hex_b0.Def_Formalism_MeanHeightDescent_DivisionInequalityWithCovolume
import Definitions.hex_e8.hex_c3.Def_Formalism_MeanHeightDescent_CovolumeFullAssemblyWeighted
import Definitions.hex_0a.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeSqSubLeSlopeSqSpan
import Definitions.hex_a0.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxSlopeExtendedLatticeGaloisLe
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.AllWt Module Matrix
noncomputable section
open GlobalTheory GlobalTheory.SlopeGal
open GlobalTheory.SlopeExt
variable {K K' V V' : Type} [Field K] [Field K'] [Algebra K K'] [AddCommGroup V] [Module K V]
  [AddCommGroup V'] [Module K' V'] {n : ℕ} (b : Basis (Fin n) K V) (ι : V →ₛₗ[algebraMap K K'] V')
namespace GlobalTheory.SlopeGal
theorem _root_.solution (h : LinearIndependent K' fun k => ι (b k)) :
    ∃ c : V' →ₗ[K'] Fin n → K', ∀ a : Fin n → K', c (∑ k, a k • ι (b k)) = a := by
  obtain ⟨c, hc⟩ := LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination K' fun k => ι (b k))
    (LinearMap.ker_eq_bot.2 h.fintypeLinearCombination_injective)
  exact ⟨c, fun a => LinearMap.congr_fun hc a⟩
end GlobalTheory.SlopeGal
