-- Prove2me | solution 1 for Formalism.L2.Ker.TE.eval_map_jetMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:38:25.390236+00:00
-- url     : https://prove2.me/submissions/be65e135-b1bc-4bb2-8a08-f647c35e46ad

import Mathlib
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_49.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BlockShape
import Definitions.hex_b0.hex_cf.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_AtZeroCompProdX
import Theorems.hex_6e.hex_49.Thm_Formalism_L2_Ker_TE_jetLin_smul
import Theorems.hex_8f.hex_ff.Thm_Formalism_L2_Ker_Shape_map_jetMap
import Theorems.hex_cf.hex_b7.Thm_Formalism_L2_Ker_evY_subD
import Theorems.hex_8e.hex_14.Thm_Formalism_L2_Ker_eval_jetLin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.TE
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {a b : ℕ}
namespace Formalism.L2.Ker.TE
theorem _root_.solution (σ : K →+* ℂ) (cD : ι → ℂ) (n : ι → ℕ) (J₀ : (DVar ι a b →₀ ℕ) → K) (κ₀ : ℂ) (G₀ : VCx ι a b → ℂ)
    (h₀ : ∀ m, σ (J₀ m) = κ₀ * jetC cD G₀ m) (Q : Pol K ι a) (y : ι × Fin b × Fin b → ℂ) :
    eval y (MvPolynomial.map σ (jetMap J₀ n Q)) =
      κ₀ * atZero G₀ (polDx cD y (MvPolynomial.map σ Q * ∏ τ, frDet ℂ a τ ^ n τ)) := by
  rw [Shape.map_jetMap, funext h₀, jetLin_smul, LinearMap.smul_apply, smul_eval, eval_jetLin, ← evY_subD]
  rfl
end Formalism.L2.Ker.TE
