-- Prove2me | Theorems.hex_2d.hex_63.Thm_GlobalTheory_FockTransl_Jet_heis_dRho_fock
-- name    : GlobalTheory.FockTransl.Jet.heis_dRho_fock
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T22:28:16.562521+00:00
-- url     : https://prove2.me/theorems/2d630de6-da9e-59ac-9517-8d421d89d69b
-- title:
--   Jet: heis d Rho fock
-- statement:
--   The Jet construction uses the heis d Rho fock property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SumReImAddSmul.lean#L36-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SumReImAddSmul.lean#L36-L61

import Mathlib
import Definitions.hex_2a.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LamF
import Definitions.hex_50.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PureTensorOZeroEqJetP
import Definitions.hex_59.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SumReImAddSmul
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_3d.hex_c1.Thm_GlobalTheory_ThetaAlgebraic_Gen_deriv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockTransl
open Formalism.L2.Ker (VCx DVar derivAt0)
noncomputable section
open GlobalTheory GlobalTheory.FockTransl GlobalTheory.FockTransl.Jet
open Complex GlobalTheory.FockCompare GlobalTheory.OrientedHeis
variable {D : D7}

theorem GlobalTheory.FockTransl.Jet.heis_dRho_fock : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (σ : (D.what₂.Tau → ℂ) →+ AE D), IsStdChar D ψ (-1) → GlobalTheory.FockCompare.Chart θ σ → ∀ (S T : HSp D) (A : GlobalTheory.ChainFr.Fr S) (B : GlobalTheory.ChainFr.Fr T) (h : WO S T → ℂ) (x : WO S T) (z e : VCx D.what₂.Tau S.rank T.rank) (τ : D.what₂.Tau) (v : Matrix (Fin T.rank) (Fin S.rank) ℂ), GlobalTheory.FockTransl.Jet.fmR A B e τ = v → (∀ τ', τ' ≠ τ → GlobalTheory.FockTransl.Jet.fmR A B e τ' = 0) → heisO ψ S T (fockPt σ A B z) (Formalism.IndefR.Datum.dRho (heisO ψ S T) θ τ v h) x = deriv (fun t : ℝ => Complex.exp (-((Real.pi : ℂ) * Complex.I) * ((t * GlobalTheory.FockTransl.Jet.omF A B z e : ℝ) : ℂ)) * heisO ψ S T (fockPt σ A B (z + t • e)) h x) 0 := by sorry
