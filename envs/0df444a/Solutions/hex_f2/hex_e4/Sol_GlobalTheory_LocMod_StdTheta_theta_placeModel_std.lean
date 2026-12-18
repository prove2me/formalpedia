-- Prove2me | solution 1 for GlobalTheory.LocMod.StdTheta.theta_placeModel_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-17T22:51:40.424786+00:00
-- url     : https://prove2.me/submissions/b5617f87-071e-4a6e-b6e8-8dd27afcac0e

import Mathlib
import Definitions.hex_d3.hex_55.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TiedAt
import Definitions.hex_d1.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TensorOneApply
import Definitions.hex_c0.hex_4b.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FourUniq
import Definitions.hex_23.hex_33.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_IpTheta
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_ce.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtendByZeroMemCompletedLatticeSource
import Definitions.hex_0c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StandardLatticeHalfEqDoubleAnnihilatorStatement
import Definitions.hex_80.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFiniteRepsHalfStandardHomModNsmulStatement
import Definitions.hex_60.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiniteQuotientAnnihilatorStandardLatticeConjHalfStatement
import Definitions.hex_66.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PlaceModelStandardLatticeValuesAreTheta
import Theorems.hex_33.hex_fe.Thm_GlobalTheory_LocMod_StdTheta_theta_of_facts
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_7c.hex_0e.Thm_GlobalTheory_T_exists_finite_reps_half_standardHom_mod_nsmul
import Theorems.hex_0d.hex_a5.Thm_GlobalTheory_T_finite_quotient_annihilator_standardLattice_conjHalf
import Theorems.hex_22.hex_d8.Thm_GlobalTheory_T_standard_lattice_half_eq_double_annihilator


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.SeeSaw GlobalTheory.AdForm GlobalTheory.LocMod
noncomputable section
open GlobalTheory GlobalTheory.LocMod GlobalTheory.LocMod.StdTheta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.Fin
variable {D : D7}
namespace GlobalTheory.LocMod.StdTheta
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → ∀ (S T : HSp D) (Q : Finset (Formalism.L2.DIV.Pl D.host.E)) (E₂ : AE D), IsIdemSum E₂ Q → ∀ (f₀ : WO S T → ℂ) (T' : (WO S T → ℂ) →ₗ[ℂ] (WO S T → ℂ)), IsThetaFunO ψ S T f₀ → IsLatVac (heisO ψ S T) (stdHom S T) f₀ → IsPlaceModel ψ (symplO S T) (heisO ψ S T) E₂ (stdHom S T) 1 f₀ T' → ∀ Φ, IsSBHalf E₂ (stdHom S T) Φ → IsThetaFunO ψ S T (T' Φ) := by
  intro D ψ hψ S T Q E₂ hE f₀ T' hf₀ _ hPM Φ hΦ
  exact theta_of_facts ψ hψ S T E₂ hE.2 (GlobalTheory.T.standard_lattice_half_eq_double_annihilator D ψ hψ S T Q E₂ hE) (GlobalTheory.T.exists_finite_reps_half_standardHom_mod_nsmul D S T Q E₂ hE)
    (GlobalTheory.T.finite_quotient_annihilator_standardLattice_conjHalf D ψ hψ S T Q E₂ hE) f₀ T' hf₀ hPM Φ hΦ
end GlobalTheory.LocMod.StdTheta
