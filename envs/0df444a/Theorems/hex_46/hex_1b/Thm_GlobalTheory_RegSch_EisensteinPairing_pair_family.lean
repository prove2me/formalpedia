-- Prove2me | Theorems.hex_46.hex_1b.Thm_GlobalTheory_RegSch_EisensteinPairing_pair_family
-- name    : GlobalTheory.RegSch.EisensteinPairing.pair_family
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T19:03:44.816018+00:00
-- url     : https://prove2.me/theorems/461b89b7-b0a2-5e9e-9d6d-80ad8a2ffefb
-- title:
--   Eisenstein Pairing: pair family
-- statement:
--   The Eisenstein Pairing construction uses the pair family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MeanPairingEisensteinSimplePole.lean#L98-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MeanPairingEisensteinSimplePole.lean#L98-L127

import Mathlib
import Definitions.hex_eb.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegrableUnitaryQuotientHeightPowMulRapidlyDecr
import Definitions.hex_55.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StabilizerInductionLaw
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
import Definitions.hex_aa.hex_82.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_EisRegularAtOfEisPoleLE
import Definitions.hex_aa.hex_f0.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_MeanPair
import Definitions.hex_6b.hex_97.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__RegularisingElement_c4d0484ca0a42e44
import Definitions.hex_bb.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinResidue_55541319c20c5c51
import Definitions.hex_a1.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__FirstTermIdentitySchrodinger_d294fa2642a8bb3e
import Definitions.hex_af.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinMaximalParabolic_ba70374362366937
import Definitions.hex_c2.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinPolesStd_3ec38415b2a08096
import Definitions.hex_18.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinSimplePoleOfDoublingMethod_eea702fa33a2d0b6
import Definitions.hex_87.hex_79.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilThetaConvergence_fa24687589fc1f8b
import Definitions.hex_2a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableOneP
import Definitions.hex_27.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MeanPairingEisensteinSimplePole
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal TensorProduct Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW GlobalTheory.RegSch
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (swSec sZero IsKFinVec)
open GlobalTheory.Core.Rk.SW (sch)
open GlobalTheory.Mem.AutSpace (SmFun)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Filter Topology Set Metric
open GlobalTheory GlobalTheory.RegSch GlobalTheory.RegSch.EisensteinPairing
variable {D : D7} {T T₀ : HSp D} {r : ℕ} {d : HypDec T T₀ r} {b : GL (Fin T.rank) (AE D)} {s₀ : ℂ} {j k : ℕ}

theorem GlobalTheory.RegSch.EisensteinPairing.pair_family {m : Measure (GA D T)} (hm : m.IsHaarMeasure) {F : GA D T → ℂ} (hF : GlobalTheory.Grow.RapidDec T F)
    {A : ℂ → GA D T → ℂ} {ε : ℝ} (hinv : ∀ s ∈ ball s₀ ε, ∀ γ ∈ GQ T, ∀ h, A s (γ * h) = A s h)
    (hd : ∀ h, DifferentiableOn ℂ (A · h) (ball s₀ ε))
    (hc : ContinuousOn (fun x : ℂ × GA D T => A x.1 x.2) (ball s₀ ε ×ˢ univ)) {C : ℝ} {N : ℕ}
    (hb : ∀ s ∈ ball s₀ ε, ∀ h, ‖A s h‖ ≤ C * GlobalTheory.Grow.height T h ^ N) :
    (∀ s ∈ ball s₀ ε, Integrable (descend (GQ T) fun h => F h * A s h) (autMeasure T m)) ∧
      DifferentiableOn ℂ (fun s => meanPair T m F (A s)) (ball s₀ ε) := by sorry
