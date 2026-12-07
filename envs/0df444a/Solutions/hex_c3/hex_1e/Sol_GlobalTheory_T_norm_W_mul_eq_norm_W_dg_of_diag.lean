-- Prove2me | solution 1 for GlobalTheory.T.norm_W_mul_eq_norm_W_dg_of_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:21:34.127609+00:00
-- url     : https://prove2.me/submissions/c17b4b67-9402-4fe0-8c3f-3ffaab49a9ea

import Mathlib
import Definitions.hex_3b.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormWBorelMul
import Definitions.hex_e2.hex_68.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_ad.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerNormDiagonalReductionAltBis
import Theorems.hex_5c.hex_40.Thm_GlobalTheory_CompanionTheory_MajIwaK_norm_W_borel_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.GA
open scoped NumberField.AdeleRing Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (V : Submodule ℂ (Ad3.K.G3K K → ℂ)), Ad3.K.WhAK V → ∀ W ∈ V, ∀ β ∈ (Reduction.adelicBorel : Subgroup (Ad3.K.G3K K)), ∀ t1 t2 t3 : (𝔸[K])ˣ, (β : Matrix (Fin 3) (Fin 3) 𝔸[K]) 0 0 = t1 → (β : Matrix (Fin 3) (Fin 3) 𝔸[K]) 1 1 = t2 → (β : Matrix (Fin 3) (Fin 3) 𝔸[K]) 2 2 = t3 → ∀ k : Ad3.K.G3K K, ‖W (β * k)‖ = ‖W (Ad3.dg (t1 * t2⁻¹ * (t2 * t3⁻¹)) (t2 * t3⁻¹) 1 * k)‖ := by
  first | exact @GlobalTheory.CompanionTheory.MajIwaK.norm_W_borel_mul | exact GlobalTheory.CompanionTheory.MajIwaK.norm_W_borel_mul | (intros; apply GlobalTheory.CompanionTheory.MajIwaK.norm_W_borel_mul <;> assumption)
end _root_.GlobalTheory.T
