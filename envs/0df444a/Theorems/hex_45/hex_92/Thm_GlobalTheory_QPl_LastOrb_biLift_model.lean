-- Prove2me | Theorems.hex_45.hex_92.Thm_GlobalTheory_QPl_LastOrb_biLift_model
-- name    : GlobalTheory.QPl.LastOrb.biLift_model
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T16:20:27.95642+00:00
-- url     : https://prove2.me/theorems/4592c5e5-73d0-5135-abd2-18eacaecb440
-- title:
--   Last Orb: bi Lift model
-- statement:
--   The Last Orb construction uses the bi Lift model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoubleThetaLiftLastStepsCouplingCosetOrbitInvari.lean#L295-L329
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoubleThetaLiftLastStepsCouplingCosetOrbitInvari.lean#L295-L329

import Mathlib
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CosInj
import Definitions.hex_ae.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfHasValueAtInfinite
import Definitions.hex_e4.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawLastTwoStepsValueFixedLevelPlaces
import Definitions.hex_6c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeeSawDoubleLiftAdditive
import Definitions.hex_61.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastTwoStepsDoubleLiftPeriodEqIntegral
import Definitions.hex_9b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawWeilBiActionCommutes
import Definitions.hex_9c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermiti
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_e9.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationTwoVariableModelAndLineExte
import Definitions.hex_f7.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsBiThetaIffJoin
import Definitions.hex_c8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisOFinsetSum
import Definitions.hex_34.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistPlaceLastTwoStepEntriesSchwartzBruhat
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_33.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleThetaLiftLastStepsCouplingCosetOrbitInvari
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_31.hex_61.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_app
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.QPl ValuativeRel
open GlobalTheory.PosOne (toOne Covers TriPos)
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal fl opEFJ IsQuotIntFJ RFJ)
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (IsCO)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.QPl GlobalTheory.QPl.LastOrb
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.QPl.LastOrb.biLift_model (p : Place D k) {ψ : AddChar (AF D.host.F) ℂ} {A S X : HSp D} {χ χ' : (AE D)ˣ →* Circle} {oma : Om A S}
    {omb : Om S X} (ha : IsWeilDatumO ψ A S χ χ oma) (hb : IsWeilDatumO ψ S X χ' χ' omb) {μ μ' : kˣ →* ℂˣ}
    (hμ : p.IsComp χ⁻¹ μ) (hμ' : p.IsComp χ'⁻¹ μ') {n n' n'' : Type} [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n'] [Fintype n''] [DecidableEq n''] {FA : Frame k A.rank n'} {FS : Frame k S.rank n} {FX : Frame k X.rank n''}
    {Λ} (hΛ : p.IsBiModel ψ FA FS FX Λ) (κ : GL n k) {c₁ : WO A S →₀ ℂ} {c₂ : WO S X →₀ ℂ}
    (h₁ : ∀ u ∈ c₁.support, IsHalf (1 - (p.e + cA D p.e)) u) (h₂ : ∀ u ∈ c₂.support, IsHalf (1 - (p.e + cA D p.e)) u)
    (he : (p.e + cA D p.e) * (p.e + cA D p.e) = p.e + cA D p.e)
    (Ξ₁ : SB (Matrix n n' k)) (Ξ₂ : SB (Matrix n'' n k)) (Ξ Ξ' : SB (Matrix n n' k × Matrix n'' n k))
    (hΞ : ∀ q, Ξ.1 q = Ξ₁.1 q.1 * Ξ₂.1 q.2) (hΞ' : ∀ q, Ξ'.1 q = om μ 1 κ Ξ₁.1 q.1 * om μ' κ 1 Ξ₂.1 q.2)
    (hth : IsBiTheta ψ A S X (biComb ψ A S X c₁ c₂ (Λ Ξ))) (vA : Vol A) (vS : Vol S) (φ : GA D A → ℂ) :
    biLift oma omb vA vS φ (biComb ψ A S X c₁ c₂ (Λ Ξ')) = biLift oma omb vA vS φ (biComb ψ A S X c₁ c₂ (Λ Ξ)) := by sorry
