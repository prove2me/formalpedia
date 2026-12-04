-- Prove2me | solution 1 for GlobalTheory.HolRead.MultDer.rder_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:52:24.138937+00:00
-- url     : https://prove2.me/submissions/858a34d5-2124-47d8-ace2-40a7e4ebe70c

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_56.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVectorsUnitaryRepStableConjSkewAdjointStatement
import Definitions.hex_0d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtSobolevContinuousOrbitStatement
import Definitions.hex_af.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteSeriesModelUnitaryIrreducibleOrthonormal
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ConjAtFixedIff
import Definitions.hex_82.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightDerivativeMultiplicityMapValueEq
import Theorems.hex_c5.hex_b1.Thm_GlobalTheory_HolRead_MultDer_smoothVec_of_mem
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm
import Theorems.hex_74.hex_e6.Thm_GlobalTheory_HolDict_ModelRep_model_rep
import Theorems.hex_72.hex_89.Thm_GlobalTheory_SmVec_exp_mem_UH
import Theorems.hex_50.hex_6d.Thm_GlobalTheory_SmoothAutCheck_exp_mem_UH
import Theorems.hex_2d.hex_1c.Thm_GlobalTheory_SmoothAutCheck_gramAt_herm
import Theorems.hex_da.hex_bf.Thm_GlobalTheory_SmoothAutCheck_gramAt_unit
import Theorems.hex_d9.hex_bb.Thm_GlobalTheory_T_hasDerivAt_sobolevContinuous_orbit
import Theorems.hex_cb.hex_a2.Thm_GlobalTheory_T_smoothVectors_unitaryRep_stable_conj_skewAdjoint


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolRead
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolRead GlobalTheory.HolRead.MultDer
namespace GlobalTheory.HolRead.MultDer
theorem _root_.solution : ∀ (D : D7) (θ : InfFam D) (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (J : Set (GA D V)) (χ : GA D V → ℂ) (T : MMap M), IsInfFam θ → IsMultMap θ M J χ T → ∀ (v : M.Vec) (τ : D.what₂.Tau), SmoothVec (lieAt V τ) (M.rep τ) (v τ : M.H τ) ∧ ∀ X ∈ lieAt V τ, ∃ u : M.sm τ, (u : M.H τ) = dRep (M.rep τ) X (v τ : M.H τ) ∧ Rder θ V τ X (T v) = T (Function.update v τ u) := by
  intro D θ V S M J χ T _ hT v τ
  have hs := smoothVec_of_mem M τ (v τ).2
  refine ⟨hs, fun X hX => ?_⟩
  have hH := GlobalTheory.SmoothAutCheck.gramAt_herm V τ
  have hU := GlobalTheory.SmoothAutCheck.gramAt_unit V τ
  have hπ := (GlobalTheory.HolDict.ModelRep.model_rep D V S M τ).2.1
  obtain ⟨h1, -, h3⟩ := GlobalTheory.T.smoothVectors_unitaryRep_stable_conj_skewAdjoint _ _ _ _ hH hU hπ _ hs
  refine ⟨⟨_, Submodule.subset_span (h3 X hX).1⟩, rfl, ?_⟩
  funext x
  obtain ⟨ℓ, hℓ, hℓT⟩ := hT.cont τ v x
  have hd := GlobalTheory.T.hasDerivAt_sobolevContinuous_orbit _ _ _ _ hH hU hπ _ hs ℓ hℓ X hX
  rw [← hℓT]
  have e : (fun t : ℝ => T v (x * oneP θ V τ X t)) =
      fun t : ℝ => ℓ (M.rep τ (NormedSpace.exp (t • X)) (v τ : M.H τ)) := by
    funext t
    have hg := GlobalTheory.SmoothAutCheck.exp_mem_UH hU hX t
    let w : M.sm τ := ⟨_, Submodule.subset_span (h1 _ hg)⟩
    have h4 := congrFun (hT.equiv τ _ hg v w rfl) x
    exact ((hℓT w).trans h4).symm
  show deriv (fun t : ℝ => T v (x * oneP θ V τ X t)) 0 = _
  rw [e]
  exact hd.deriv
end GlobalTheory.HolRead.MultDer
