-- Prove2me | Theorems.hex_46.hex_7a.Thm_GlobalTheory_TensRep_exists_transport
-- name    : GlobalTheory.TensRep.exists_transport
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T22:42:18.500492+00:00
-- url     : https://prove2.me/theorems/467a745c-0b7a-55e9-a495-0d3939c5960c
-- title:
--   Tens Rep: exists transport
-- statement:
--   The Tens Rep construction uses the exists transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdelicTransportMeasureSecond.lean#L94-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdelicTransportMeasureSecond.lean#L94-L171

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_a6.hex_27.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_TopfBasis
import Definitions.hex_b8.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsCuspHom
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_bd.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVectorAutomorphicDerivatives
import Definitions.hex_30.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedHolomorphicFormEqMultiplicitySpaceValue
import Definitions.hex_49.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightRegularRepUnitaryStronglyContinuous
import Definitions.hex_ce.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvariantExtensionIntegrableOnCompact
import Definitions.hex_3d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousMultilinearMapOfInnerProd
import Definitions.hex_76.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicTransportMeasureSecond
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TensRep
open MeasureTheory Formalism.MainNotions.S GlobalTheory.RightRegFund
open scoped Pointwise

theorem GlobalTheory.TensRep.exists_transport (I : AutInst) (μf : Measure I.Gf) [μf.IsHaarMeasure] [SigmaFinite μf] (fund : Set I.GA)
    (hfund : I.IsFundDom (I.muA μf) fund) (R : I.GA → (I.L2 μf fund →L[ℂ] I.L2 μf fund))
    (hR : I.IsRightReg μf fund R) {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (T : G ≃* I.GA) (hT : Continuous T) (hT' : Continuous T.symm) :
    ∃ (μ : Measure G) (ρ : G →* (I.L2 μf fund →L[ℂ] I.L2 μf fund)), μ.IsHaarMeasure ∧ μ.IsMulRightInvariant ∧
      (∀ g, ρ g = R (T g)) ∧ (∀ p : G → Prop, (∀ᵐ x ∂μ, p x) → ∀ᵐ y ∂(I.muA μf), p (T.symm y)) ∧
      (∀ C, IsCompact C → ∃ M : ℝ, ∀ v : I.L2 μf fund, IntegrableOn (fun x => I.ext v (T x)) C μ ∧
        ∫ x in C, ‖I.ext v (T x)‖ ∂μ ≤ M * ‖v‖) ∧
      (∀ (a : ℂ) (v w : I.L2 μf fund),
        (fun x => I.ext (a • v + w) (T x)) =ᵐ[μ] fun x => a * I.ext v (T x) + I.ext w (T x)) ∧
      (∀ g v, ‖ρ g v‖ = ‖v‖) ∧ (∀ v, Continuous fun g => ρ g v) ∧
      (∀ g v, (fun x => I.ext (ρ g v) (T x)) =ᵐ[μ] fun x => I.ext v (T (x * g))) ∧
      (∀ γ, T γ ∈ I.GFset → ∀ v : I.L2 μf fund, (fun x => I.ext v (T (γ * x))) =ᵐ[μ] fun x => I.ext v (T x)) ∧
      ∀ g : ℕ, 1 ≤ g → ∃ U : Subgroup G, IsOpen (U : Set G) ∧ ∀ k ∈ U, (T k).2 ∈ I.Kg g := by sorry
