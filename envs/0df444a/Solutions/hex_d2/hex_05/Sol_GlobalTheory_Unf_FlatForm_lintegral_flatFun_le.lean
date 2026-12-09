-- Prove2me | solution 1 for GlobalTheory.Unf.FlatForm.lintegral_flatFun_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T20:42:12.98257+00:00
-- url     : https://prove2.me/submissions/97b54a23-8ad3-4728-b06e-1b2f4820a257

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_ac.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedCoordinateThetaFunLeSchwartzMajorantLevelStatement
import Definitions.hex_3b.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegrableSchwartzMajorantPullbackUnitriangularStatement
import Definitions.hex_0b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergOperatorThetaFunctionalMixedSourceModeStatement
import Definitions.hex_19.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergSupSobolevSeminormThetaLawsStatement
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_5d.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapIntegrableAndBoundedLinearForm
import Theorems.hex_e5.hex_cd.Thm_GlobalTheory_Unf_FlatForm_enorm_flatFun_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_65.hex_30.Thm_GlobalTheory_T_integrable_schwartzMajorant_pullback_unitriangular
import Theorems.hex_3a.hex_7d.Thm_GlobalTheory_T_mixedCoordinate_thetaFun_le_schwartz_majorant_level
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open scoped ComplexOrder ENNReal NNReal ContDiff
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.FlatForm
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
namespace GlobalTheory.Unf.FlatForm
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) {θ : InfFam D} (hθ : IsInfFam θ) {V V₀ W W₀ : HSp D} {ρ σ : ℕ}
    (dV : HypDec V V₀ ρ) (dW : HypDec W W₀ σ) (vS : VolM D W.rank ρ) (vT : VolM D σ V₀.rank) (vU : VolU D ρ)
    (x : Matrix (Fin W.rank) (Fin ρ) D.host.E) (hx : LinearIndependent D.host.E x.transpose) (y : Mx D V₀.rank σ)
    (U : AddSubgroup (WO V W)) (hU : IsOpen (U : Set (WO V W))) :
    ∃ (N : ℕ) (C : ℝ≥0), ∀ f ∈ GlobalTheory.Size.thetaLevel ψ V W U, ∀ w,
      ∫⁻ u, ‖flatFun ψ dV dW vS.μ vS.𝓕 vT.μ vT.𝓕 (rat x) y f w u‖ₑ ∂vU.ν ≤ C * supSob ψ θ N f := by
  obtain ⟨K, hK, hKC⟩ := GlobalTheory.T.mixedCoordinate_thetaFun_le_schwartz_majorant_level D ψ hψ θ hθ V V₀ W ρ dV vS U hU
  obtain ⟨N, hN⟩ := GlobalTheory.T.integrable_schwartzMajorant_pullback_unitriangular D θ hθ W.rank ρ vU x hx
  obtain ⟨C, hC⟩ := hKC N
  have hI := hN K hK
  have hIfin : ∫⁻ u, ENNReal.ofReal (maj θ K N ((rat x : Mx D W.rank ρ) ⬝ u.1.1)) ∂vU.ν ≠ ⊤ :=
    hI.lintegral_lt_top.ne
  refine ⟨N, C * (∫⁻ u, ENNReal.ofReal (maj θ K N ((rat x : Mx D W.rank ρ) ⬝ u.1.1)) ∂vU.ν).toNNReal,
    fun f hf w => ?_⟩
  calc ∫⁻ u, ‖flatFun ψ dV dW vS.μ vS.𝓕 vT.μ vT.𝓕 (rat x) y f w u‖ₑ ∂vU.ν
      ≤ ∫⁻ u, (↑C * supSob ψ θ N f) * ENNReal.ofReal (maj θ K N ((rat x : Mx D W.rank ρ) ⬝ u.1.1)) ∂vU.ν :=
        lintegral_mono fun u => enorm_flatFun_le dV dW hψ vT.covol.2.2 f (rat x)
          (fun x' => ↑C * supSob ψ θ N f * ENNReal.ofReal (maj θ K N x')) (hC f hf) y w u
    _ = (↑C * supSob ψ θ N f) * ∫⁻ u, ENNReal.ofReal (maj θ K N ((rat x : Mx D W.rank ρ) ⬝ u.1.1)) ∂vU.ν :=
        lintegral_const_mul'' _ hI.1.aemeasurable.ennreal_ofReal
    _ = _ := by rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hIfin]; ring
end GlobalTheory.Unf.FlatForm
