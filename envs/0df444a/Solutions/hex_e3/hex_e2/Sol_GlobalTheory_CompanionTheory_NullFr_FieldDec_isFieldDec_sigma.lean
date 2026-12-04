-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NullFr.FieldDec.isFieldDec_sigma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T16:34:16.657991+00:00
-- url     : https://prove2.me/submissions/58e03f5a-30f6-4858-b7f0-e865d41a7dd1

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_42.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsFieldIdemOne
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Definitions.hex_ae.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOrConjOfPlaceOf
import Definitions.hex_03.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompInfSingleInfSelf
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_a0.hex_00.Thm_GlobalTheory_IdemModTwo_SplitAt_orth
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter GlobalTheory.CompanionTheory.NullFr
open scoped NNReal ENNReal Matrix
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NullFr GlobalTheory.CompanionTheory.NullFr.FieldDec
open scoped TensorProduct
open NumberField IsDedekindDomain
namespace GlobalTheory.CompanionTheory.NullFr.FieldDec
theorem _root_.solution {A : Type} [CommRing A] {P : Type} [Fintype P] {u : P → A}
    (horth : ∀ p q, p ≠ q → u p * u q = 0) {ι : P → Type} [∀ p, Fintype (ι p)] {f : ∀ p, ι p → A}
    (hf : ∀ p, IsFieldDec (u p) (f p)) :
    IsFieldDec (∑ p, u p) (fun x : (Σ p, ι p) => f x.1 x.2) := by
  classical
  have hu : ∀ p i, f p i * u p = f p i := fun p i => by
    rw [← (hf p).sum, Finset.mul_sum, Finset.sum_eq_single i]
    · exact (hf p).field i |>.idem
    · exact fun j _ hj => (hf p).orth i j hj.symm
    · exact fun h => absurd (Finset.mem_univ i) h
  refine ⟨fun x => (hf x.1).field x.2, ?_, ?_⟩
  · rintro ⟨p, i⟩ ⟨q, j⟩ h
    by_cases hpq : p = q
    · subst hpq
      exact (hf p).orth i j fun e => h (by rw [e])
    · show f p i * f q j = 0
      rw [← hu p i, ← hu q j]
      calc f p i * u p * (f q j * u q) = f p i * f q j * (u p * u q) := by ring
        _ = 0 := by rw [horth p q hpq, mul_zero]
  · rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun p _ => (hf p).sum
end GlobalTheory.CompanionTheory.NullFr.FieldDec
