-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WSum.W_mult
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:25:29.487622+00:00
-- url     : https://prove2.me/submissions/c83db970-0ddb-4d1e-a3db-a9ac2ad064f3

import Mathlib
import Definitions.hex_46.hex_29.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_BigCellDefs
import Definitions.hex_e3.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousRs
import Definitions.hex_6b.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaIntegralContinuousStatement
import Definitions.hex_69.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaIntegralLocallySummableBoundStatement
import Definitions.hex_c2.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PoissonSummationHermitianLatticeStatement
import Definitions.hex_24.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableOfLatticeDecayStatement
import Definitions.hex_99.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierOneParameterIntegralStatement
import Definitions.hex_26.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierParameterDerivativeStatement
import Definitions.hex_15.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperateMultiplierPreservesSchwartzStatement
import Definitions.hex_97.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanMultiplierTemperateStatement
import Definitions.hex_59.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterAlongOneParameterPathStatement
import Definitions.hex_e0.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectivePairingFiniteFamilyStatement
import Definitions.hex_07.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralMultiplePathTrivialCharacterStatement
import Definitions.hex_63.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableSchwartzAHaarStatement
import Definitions.hex_7a.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSumInvariantUnipotentTranslate
import Definitions.hex_51.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBoundFiniteInfinite
import Definitions.hex_71.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousHermPart
import Definitions.hex_9f.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelEisensteinCoefficientsSummable
import Theorems.hex_9a.hex_32.Thm_GlobalTheory_CompanionTheory_WSum_norm_chi
import Theorems.hex_82.hex_ba.Thm_GlobalTheory_CompanionTheory_WSum_continuous_chi
import Theorems.hex_cf.hex_6f.Thm_GlobalTheory_CompanionTheory_WSum_hasDeriv_Jt
import Theorems.hex_5f.hex_b8.Thm_GlobalTheory_CompanionTheory_WSum_tq_path
import Theorems.hex_15.hex_1c.Thm_GlobalTheory_CompanionTheory_WSum_continuous_path
import Theorems.hex_43.hex_4f.Thm_GlobalTheory_CompanionTheory_WSum_chi_path
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_de.hex_35.Thm_GlobalTheory_CompanionTheory_HermPoisson_continuous_chi
import Theorems.hex_03.hex_c6.Thm_GlobalTheory_CompanionTheory_HermVol_isClosed_hermA
import Theorems.hex_b0.hex_c5.Thm_GlobalTheory_FinWeilO_IsLatRep_cont
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_b9.hex_c3.Thm_GlobalTheory_MixModel_lattice_Mx
import Theorems.hex_bc.hex_ee.Thm_GlobalTheory_T_fourier_one_parameter_integral
import Theorems.hex_65.hex_8f.Thm_GlobalTheory_T_integrable_of_mem_schwartzA
import Theorems.hex_08.hex_25.Thm_GlobalTheory_T_poisson_summation_hermitian_lattice
import Theorems.hex_d6.hex_50.Thm_GlobalTheory_T_theta_integral_continuous
import Theorems.hex_16.hex_56.Thm_GlobalTheory_T_theta_integral_locally_summable_bound
import Theorems.hex_d6.hex_7f.Thm_GlobalTheory_ThetaAllChar_continuous_chi
import Theorems.hex_db.hex_f0.Thm_GlobalTheory_TowerRestrict_lattice_Mx
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WSum
variable {D : D7} {r : ℕ}
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.CompanionTheory.WSum
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsCharAF D.host.F ψ) {θ : InfFam D} (hθ : IsInfFam θ)
    {σ : (D.what₂.Tau → ℂ) →+ AE D} (hσ : GlobalTheory.FockCompare.Chart θ σ) {α : D.host.F}
    (hph : ∀ (t : AE D) (s : ℝ), ψ (halfTr (rs σ s * t)) =
      Complex.exp (2 * Real.pi * Complex.I * ((s * lam θ α t : ℝ) : ℂ)))
    {V : HSp D} (hm : 2 * r < V.rank) {μ : Measure (Mx D V.rank r)} (hμ : ∃ 𝓕, IsCovolOne (ratMx D V.rank r) μ 𝓕)
    {lam' : Measure (hermA D r)} {𝓖 : Set (hermA D r)} (hlam : IsCovolOneH lam' 𝓖) (a : HermE D r)
    (hmem : ∀ φ ∈ schwartzA θ V.rank r, (fun y => (multM θ α V a y : ℂ) * φ y) ∈ schwartzA θ V.rank r)
    (hMc : Continuous (multM θ α V a))
    {φ : Mx D V.rank r → ℂ} (hφ : φ ∈ schwartzA θ V.rank r) (β : HermE D r) :
    W ψ V μ lam' (fun y => (multM θ α V a y : ℂ) * φ y) β = (pairF θ α a β : ℂ) * W ψ V μ lam' φ β := by
  obtain ⟨i1, i2, i3, i4, -, -⟩ := lattice_Mx D r r
  haveI : IsTopologicalAddGroup (Mx D r r) := i1
  haveI : LocallyCompactSpace (Mx D r r) := i2
  haveI : SecondCountableTopology (Mx D r r) := i3
  haveI : T2Space (Mx D r r) := i4
  haveI : BorelSpace (Mx D r r) := ⟨rfl⟩
  haveI : BorelSpace (Mx D V.rank r) := ⟨rfl⟩
  haveI : SecondCountableTopology (hermA D r) := Topology.IsInducing.subtypeVal.secondCountableTopology
  haveI : lam'.IsAddHaarMeasure := hlam.1
  haveI : LocallyCompactSpace (hermA D r) := (GlobalTheory.CompanionTheory.HermVol.isClosed_hermA (D := D) (r := r)).locallyCompactSpace
  haveI : SFinite lam' := by
    haveI : SigmaFinite lam' := MeasureTheory.sigmaFinite_of_locallyFinite
    infer_instance
  obtain ⟨𝓕, hF⟩ := hμ
  haveI : μ.IsAddHaarMeasure := hF.1
  have hμ' : ∃ 𝓕, IsCovolOne (ratMx D V.rank r) μ 𝓕 := ⟨𝓕, hF⟩
  have hMφ := hmem φ hφ
  have cont : ∀ φ ∈ schwartzA θ V.rank r, Continuous (Jt ψ V μ φ) :=
    fun φ h => GlobalTheory.T.theta_integral_continuous D r V ψ θ μ φ hψ hθ hμ' h
  have intg : ∀ φ ∈ schwartzA θ V.rank r, Integrable (Jt ψ V μ φ) lam' := fun φ h =>
    (GlobalTheory.T.poisson_summation_hermitian_lattice D r ψ hψ lam' 𝓖 hlam _ (cont φ h) (GlobalTheory.T.theta_integral_locally_summable_bound D r V ψ θ μ φ hm hψ hθ hμ' h)).1
  have hc : ∀ (s : ℝ) y, ψ (halfTr (tq V (path hσ a s).1 y)) =
      Complex.exp (2 * Real.pi * Complex.I * ((s * multM θ α V a y : ℝ) : ℂ)) := fun s y => by
    rw [tq_path]
    exact hph _ s
  exact GlobalTheory.T.fourier_one_parameter_integral (hermA D r) lam' (path hσ a) (continuous_path hσ a) _ _ (cont φ hφ) (cont _ hMφ)
    (intg φ hφ) (intg _ hMφ) (chi ψ β) (continuous_chi hψ β) (norm_chi hψ β) (pairF θ α a β)
    (chi_path hσ hph a β)
    (hasDeriv_Jt hψ V μ (GlobalTheory.T.integrable_of_mem_schwartzA D θ hθ _ _ μ φ hφ) hMc.measurable
      (GlobalTheory.T.integrable_of_mem_schwartzA D θ hθ _ _ μ _ hMφ) (path hσ a) hc)
end GlobalTheory.CompanionTheory.WSum
