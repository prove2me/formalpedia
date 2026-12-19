-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WhitFree.coefN_eq_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T06:44:21.722236+00:00
-- url     : https://prove2.me/submissions/33dac76f-f664-497a-86ef-676343639a84

import Mathlib
import Definitions.hex_f5.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GramNear
import Definitions.hex_61.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSelfDualSiegelWeilMeasuresStatement
import Definitions.hex_89.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzFunctionSchwartzBruhatStatement
import Definitions.hex_a6.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilConvergentRangeStatement
import Definitions.hex_d8.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_EulerFactorStandardMeasureIdentityStatement
import Definitions.hex_47.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBruhatFactorizableDecompositionStatement
import Definitions.hex_0d.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorizableSiegelWeilFiniteSetStatement
import Definitions.hex_3e.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilOrbitalIntegralFormulaStatement
import Definitions.hex_6f.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilStabilizerIntegrableStatement
import Definitions.hex_c6.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EulerProductAlmostAllStandardStatement
import Definitions.hex_95.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSiegelWeilUnramifiedMeasureStatement
import Definitions.hex_c2.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanSiegelWeilMeasureStatement
import Definitions.hex_a0.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeil_ArchimedeanSiegelWeil_PlaceIntegrals_AdelicSiegelWeilCoefficientEqStatement
import Definitions.hex_4d.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeil_ArchimedeanSiegelWeil_PlaceIntegrals_BlockCoefficientLocalGlobalFactor
import Theorems.hex_c3.hex_ba.Thm_GlobalTheory_CompanionTheory_WhitFree_pure_identity
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_b7.hex_8a.Thm_GlobalTheory_T_factorizable_siegel_weil_finite_set
import Theorems.hex_d6.hex_48.Thm_GlobalTheory_T_schwartz_bruhat_factorizable_decomposition
import Theorems.hex_d6.hex_12.Thm_GlobalTheory_T_siegel_weil_orbital_integral_formula
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_51.hex_95.Thm_ReciprocityTheory_L2DbarEstimates_Ck_db
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.SiegelND
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WhitFree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhitFree
namespace GlobalTheory.CompanionTheory.WhitFree
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (hCM : IsCMExt F E σ) {M : ℕ} (J : Matrix (Fin M) (Fin M) E) (hJ : IsHermND σ J)
    {n : ℕ} (hn : 0 < n) (hM : 2 * n < M) (ψ : AddChar (AF F) ℂ) (hψ : IsCharAF F ψ)
    (dx : Measure (Fin n → Fin M → AF F ⊗[F] E)) (hdx : SdW F E σ M J (AF F) ψ n dx)
    (db : Measure (HermR (AF F) σ n)) (hdb : SdHerm F E σ (AF F) ψ n db)
    (d : ℕ) (b : Module.Basis (Fin d) F E) (laminf : Measure (Ainf F))
    (lam : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F), Measure (Fv F v))
    (hinf : GlobalTheory.CompanionTheory.SW.IsStdInf laminf) (hlam : ∀ v, GlobalTheory.CompanionTheory.SW.IsStdV v (lam v))
    (minf : HermR (Ainf F) σ n → Measure (Fin n → Fin M → Ainf F ⊗[F] E))
    (hminf : IsGramFibFree (Ainf F) σ J n (GlobalTheory.CompanionTheory.SW.coordW (Ainf F) b laminf n M)
      (GlobalTheory.CompanionTheory.SW.coordHerm (Ainf F) σ b laminf n) minf)
    (m : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F), HermR (Fv F v) σ n →
      Measure (Fin n → Fin M → Fv F v ⊗[F] E))
    (hm : ∀ v, IsGramFibFree (Fv F v) σ J n (GlobalTheory.CompanionTheory.SW.coordW (Fv F v) b (lam v) n M)
      (GlobalTheory.CompanionTheory.SW.coordHerm (Fv F v) σ b (lam v) n) (m v))
    (T : Matrix (Fin n) (Fin n) E) (hT : ∀ a c, σ (T c a) = T a c)
    (I : Measure (Fin n → Fin M → AF F ⊗[F] E))
    (hI : GlobalTheory.CompanionTheory.SW.IsEulerProd b I 1 (minf (hermOf (Ainf F) σ T hT)) (fun v => m v (hermOf (Fv F v) σ T hT)))
    (Φ : (Fin n → Fin M → AF F ⊗[F] E) → ℂ) (hΦ : GlobalTheory.Published.SiegelOneVector.IsSchwartzBruhat Φ) :
    coefN σ J ψ dx db Φ T = ∫ X, Φ X ∂I := by
  obtain ⟨k, φ, A, S, hφ, hA, hAl, hsum⟩ := GlobalTheory.T.schwartz_bruhat_factorizable_decomposition F E σ hCM M J hJ n hn hM d b Φ hΦ
  have hSB : ∀ i, GlobalTheory.Published.SiegelOneVector.IsSchwartzBruhat (pureN (φ i) (A i)) := fun i =>
    GlobalTheory.T.factorizable_siegel_weil_finite_set F E σ hCM M J hJ n hn hM d b S (φ i) (A i) (hφ i) (hA i) (hAl i)
  have hP := fun i => pure_identity σ hCM J hJ hn hM ψ hψ dx hdx db hdb d b laminf lam hinf hlam minf hminf m hm T hT I hI S
    (φ i) (hφ i) (A i) (hA i) (hAl i)
  have hΦe : Φ = fun X => ∑ i, pureN (φ i) (A i) X := funext hsum
  rw [hΦe, GlobalTheory.T.siegel_weil_orbital_integral_formula F E σ hCM M J hJ n hn hM ψ hψ dx hdx db hdb T k _ hSB, integral_finset_sum _ fun i _ => (hP i).1]
  exact Finset.sum_congr rfl fun i _ => (hP i).2
end GlobalTheory.CompanionTheory.WhitFree
