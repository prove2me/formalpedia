-- Prove2me | Theorems.hex_1d.hex_7a.Thm_GlobalTheory_FinPl_Comm_doubleThetaUnfolding_equivariant_unitaryGroups
-- name    : GlobalTheory.FinPl.Comm.doubleThetaUnfolding_equivariant_unitaryGroups
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T01:35:29.524585+00:00
-- url     : https://prove2.me/theorems/1d7ae3cb-7e9f-5340-a533-d4db5cb26175
-- title:
--   Comm: double Theta Unfolding equivariant unitary Groups
-- statement:
--   The Comm construction uses the double Theta Unfolding equivariant unitary Groups property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoubleThetaUnfoldingEquivariantUnitaryGroups.lean#L182-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoubleThetaUnfoldingEquivariantUnitaryGroups.lean#L182-L187

import Mathlib
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_e6.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegrationByPartsRightDerivativeAdelicQuotient
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_ca.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryUnimodularExistsFundamentalDomain
import Definitions.hex_35.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousIntegralCompactAutomorphicQuotientParaStatement
import Definitions.hex_13.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilRepresentationRationalTranslateSubstitutionStatement
import Definitions.hex_6c.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselToFourierJacobiHandedFamilyContinuousAutomStatement
import Definitions.hex_e0.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PairedThetaKernelContinuousAndRationallyInvarianStatement
import Definitions.hex_b6.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierJacobiHandOffAutomorphicStatement
import Definitions.hex_b2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleThetaUnfoldingEquivariantUnitaryGroups
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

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
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.Comm
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
variable {σ : ℕ} {B : BesLev D (σ + 1)} {J : JacLev D (σ + 1)} {B' : BesLev D σ} (s₁ : StepBF ψ B J) (s₂ : StepFB ψ J B')
  (l : Link B B'.L B'.ζ) (vL : VolM D B'.L.rank J.W₀.rank) {φ φ' : GA D B.A → ℂ} {Ξ₁ Ξ₁' : WO B.V₀ J.W₀ → ℂ}
  {Ξ₂ Ξ₂' : WO J.W₀ B'.V₀ → ℂ}

theorem GlobalTheory.FinPl.Comm.doubleThetaUnfolding_equivariant_unitaryGroups (hφ : IsContAut B.A φ) (h₁ : IsThetaFunO ψ B.V₀ J.W₀ Ξ₁) (h₂ : IsThetaFunO ψ J.W₀ B'.V₀ Ξ₂)
    (a : GA D B.A) (g : GA D J.W₀) (h : GA D B'.A) :
    hand0 s₁ s₂ l vL (fun x => φ (x * a)) (s₁.om₀ (B.o.emb (a, 1), g) Ξ₁) (s₂.om₀ (g, B'.o.emb (h, 1)) Ξ₂) =
      fun x => hand0 s₁ s₂ l vL φ Ξ₁ Ξ₂ (x * h) := by sorry
