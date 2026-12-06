-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.KSing.lamSing_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:19:18.641232+00:00
-- url     : https://prove2.me/submissions/be91ee56-4917-4df4-ae98-b995e3c5a3f1

import Definitions.hex_c1.hex_49.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SingularHermitian_FourierStep
import Definitions.hex_d3.hex_ec.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SingularHermitian_ContinuousMkG
import Definitions.hex_d8.hex_9b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SingularHermitian_LamSingOf
import Theorems.hex_50.hex_04.Thm_PositivityTheory_SiegelWeilFormula_KSing_charW
import Theorems.hex_16.hex_f0.Thm_PositivityTheory_SiegelWeilFormula_KSing_cont_nr
import Theorems.hex_4f.hex_c3.Thm_PositivityTheory_SiegelWeilFormula_KSing_fc_avg
import Theorems.hex_11.hex_e2.Thm_PositivityTheory_SiegelWeilFormula_KSing_nb_add
import Theorems.hex_b3.hex_be.Thm_PositivityTheory_SiegelWeilFormula_KSing_nb_rat
import Theorems.hex_c5.hex_04.Thm_PositivityTheory_SiegelWeilFormula_KSing_nbw
import Theorems.hex_4e.hex_1a.Thm_PositivityTheory_SiegelWeilFormula_KSing_split
import Theorems.hex_b2.hex_2b.Thm_PositivityTheory_SiegelWeilFormula_KSing_twoSidedW
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
namespace PositivityTheory.SiegelWeilFormula.KSing
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
theorem fourierStep (hCE : CoefEx) (hFZ : FourierZero) (hAux : AuxiliaryPrimeFunction) (d : SD σ) (R : RD d) (w : InfinitePlace F)
    (f : d.G → ℂ) (hf : Continuous f) (hinv : ∀ γ ∈ rat2 σ d.Y, ∀ g, f (γ * g) = f g)
    (hL : ∀ L ∈ d.lamSet, L f = 0) (ψ₀ : (Fin d.n → Fin d.n → ℝ) → ℂ) (hψ : IsSingTest ψ₀)
    (nr : (Fin d.n → Fin d.n → ℝ) → GR d.n) (hnr : ∀ x, mR (nr x) = nU (herm x)) :
    ∀ z, ∫ x, f (R.ι w (nr x) * z) * ψ₀ x = 0 := by
  obtain ⟨-, -, hG, hLC, -, hSC⟩ := hAux F E σ d
  haveI := hG
  haveI := hLC
  haveI := hSC
  obtain ⟨nb, lam, 𝓖, hCD⟩ := hCE F E σ d
  obtain ⟨β, hβc, hβ⟩ := nbw d R w hCD.1 nr hnr
  have hnrc := cont_nr nr hnr
  have hφc : Continuous fun y : d.G => ∫ x, f (R.ι w (nr x) * y) * ψ₀ x := by
    have hc : Continuous (Function.uncurry fun (y : d.G) (x : Fin d.n → Fin d.n → ℝ) => f (R.ι w (nr x) * y) * ψ₀ x) :=
      (hf.comp (((R.cont w).comp (hnrc.comp continuous_snd)).mul continuous_fst)).mul (hψ.1.comp continuous_snd)
    have h1 := continuous_parametric_integral_of_continuous (μ := (volume : Measure (Fin d.n → Fin d.n → ℝ))) hc
      hψ.2.1.isCompact
    refine h1.congr fun y => ?_
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  have hφinv : ∀ β₀ ∈ nF σ d.Y d.b, ∀ g, (fun y : d.G => ∫ x, f (R.ι w (nr x) * y) * ψ₀ x) (nb β₀ * g) =
      (fun y : d.G => ∫ x, f (R.ι w (nr x) * y) * ψ₀ x) g := by
    intro β₀ hβ₀ g
    simp only
    congr 1
    funext x
    rw [hβ x, ← mul_assoc, ← nb_add d hCD.1, add_comm, nb_add d hCD.1, mul_assoc, hinv _ (nb_rat d hCD.1 hβ₀)]
  have hφco : ∀ T g, fc d.B.ψ d.b nb lam 𝓖 (fun y : d.G => ∫ x, f (R.ι w (nr x) * y) * ψ₀ x) T g = 0 := by
    intro T g
    rw [fc_avg d R w hG hCD f hf hinv ψ₀ hψ.1 hψ.2.1 nr hnr β hβc hβ T g]
    by_cases hT : T.1.1.det = 0
    · obtain ⟨β', hβ'h, hβ'd, hβ'e⟩ := charW d R w hCD.1 nr hnr β hβ T
      simp_rw [hβ'e]
      rw [hψ.2.2 β' hβ'h (hβ'd hT), mul_zero]
    · have h0 := hL (fun f => fc d.B.ψ d.b nb lam 𝓖 f T g) ⟨nb, lam, 𝓖, T, g, hCD, hT, rfl⟩
      rw [show fc d.B.ψ d.b nb lam 𝓖 f T g = 0 from h0, zero_mul]
  intro z
  exact congrFun (hFZ F E σ d nb lam 𝓖 hCD _ hφc hφinv hφco) z
end PositivityTheory.SiegelWeilFormula.KSing
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KSing
theorem solution (hCE : CoefEx) (hFZ : FourierZero) (hDW : DenseW) (hAux : AuxiliaryPrimeFunction) : LamSing := by
  intro F E _ _ _ _ _ σ d R w f hf hinv hlam ψ₀ hψ nb hnb g a b
  have htg : IsTopologicalGroup d.G := (hAux F E σ d).2.2.1
  have h0 := fourierStep hCE hFZ hAux d R w f hf hinv hlam ψ₀ hψ nb hnb
  obtain ⟨y, x, rfl, hx⟩ := split d R w g
  have h2 := twoSidedW hDW d R w htg f hf hinv ψ₀ hψ.1 hψ.2.1 nb hnb h0 x (y * a) b
  refine Eq.trans ?_ h2
  congr 1
  funext t
  congr 2
  rw [mul_assoc, hx, ← mul_assoc, ← map_mul]
  simp only [mul_assoc]
