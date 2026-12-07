-- Prove2me | solution 1 for GlobalTheory.T.differentiable_partial_zeta_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:17:10.867061+00:00
-- url     : https://prove2.me/submissions/12b490aa-6b55-4542-af1d-940df908c98d

import Mathlib
import Definitions.hex_da.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiablePartialZetaIntegral
import Mathlib
import Definitions.hex_83.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModuleCpowDetInverseTwist
import Definitions.hex_67.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiablePartialZetaIntegralStatement
import Theorems.hex_40.hex_cf.Thm_GlobalTheory_CompanionTheory_RSZeta_differentiable_Zp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (μ : Measure G2) (𝓕 : Set G2) (mK : Measure KA) (𝓓 : Set Jd) (H : G2 → ℂ) (Φ : (Fin 2 → 𝔸[ℚ]) → ℂ) (c : HeckeCharacter ℚ),
  Ad3.R.G3 → Set0 μ 𝓕 mK 𝓓 → Aut H → Φ ∈ Adele2.schwartzBruhat2 ℚ → Differentiable ℂ (GlobalTheory.CompanionTheory.RSZeta.Zp μ 𝓕 H c Φ) := by
  first | exact @GlobalTheory.CompanionTheory.RSZeta.differentiable_Zp | exact GlobalTheory.CompanionTheory.RSZeta.differentiable_Zp | (intros; apply GlobalTheory.CompanionTheory.RSZeta.differentiable_Zp <;> assumption)
end _root_.GlobalTheory.T
