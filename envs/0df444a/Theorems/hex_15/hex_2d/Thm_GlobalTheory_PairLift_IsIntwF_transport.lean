-- Prove2me | Theorems.hex_15.hex_2d.Thm_GlobalTheory_PairLift_IsIntwF_transport
-- name    : GlobalTheory.PairLift.IsIntwF.transport
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:15:33.59096+00:00
-- url     : https://prove2.me/theorems/152d1318-b24e-53ff-a1da-ea85a7938450
-- title:
--   Is Intw F: transport
-- statement:
--   The Is Intw F construction uses the transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CuspAlongOfPairLifts.lean#L120-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CuspAlongOfPairLifts.lean#L120-L181

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_0e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasInfExpOfOrder
import Definitions.hex_ea.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKTypesJointShapeBlockUnitaryStatement
import Definitions.hex_66.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKTypesJointShapeBlockInUnitarySStatement
import Definitions.hex_5d.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealThetaRuleExchangePairMembersStatement
import Definitions.hex_97.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SignedUnitaryGroupCompatStatement
import Definitions.hex_16.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesModelConjugateTransferStatement
import Definitions.hex_76.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorFrameChangeSameCartanStatement
import Definitions.hex_bd.hex_91.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianAdjointLawsStandardCharacterStatement
import Definitions.hex_d2.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNegatedSpaceDiscreteSeriesModelTransportStatement
import Definitions.hex_b7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsConjWeilDatumExchangedPairStatement
import Definitions.hex_94.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsConjAdjointPullbackBijectionStatement
import Definitions.hex_c7.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealThetaIntertwinerAdjointIsRealThetaIntertwineStatement
import Definitions.hex_3c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowerTowerLiftsVanishOnFockStatement
import Definitions.hex_99.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowerTowerLiftsVanishOfVanishOnFockStatement
import Definitions.hex_0e.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftsCuspidalOfLowerTowerLiftsVanishStatement
import Definitions.hex_a2.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairThetaLiftFactorsThroughIntertwinerStatement
import Definitions.hex_c7.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientThetaParamsAddBlockArrowStatement
import Definitions.hex_79.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientThetaParamsRemoveBlockArrowStatement
import Definitions.hex_d9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientThetaParamsColumnArrowsStatement
import Definitions.hex_61.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientThetaParamsLastRowArrowsStatement
import Definitions.hex_52.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspAlongOfPairLifts
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PairLift
variable {D : D7} {θ : InfFam D}
variable {A B : HSp D} {SA SB SA₁ SB₁ : D.what₂.Tau → SPar} {MA : DSModel A SA} {MB : DSModel B SB} {εA εB : Bool}
  {MA₁ : DSModel (sgn εA A) SA₁} {MB₁ : DSModel (sgn εB B) SB₁} {σ : ℂ →+* ℂ} {κA : SmT MA₁ ≃+ SmT MA}
  {κB : SmT MB₁ ≃+ SmT MB}

theorem GlobalTheory.PairLift.IsIntwF.transport (hθ : IsInfFam θ) (hσ : IdOrConj σ) (hA : ModelTr σ εA θ MA₁ MA κA)
    (hB : ModelTr σ εB θ MB₁ MB κB) {Z P : Type} {ω : GA D B × GA D A →* Module.End ℂ (Z → ℂ)} {pt : P → Z → ℂ}
    {It : P → SmT MA →ₗ[ℂ] SmT MB} (H : IsIntwF θ MB MA ω pt It) {ρ : ℂ →+* ℂ} (hρ : IdOrConj ρ)
    {α : WO (sgn εB B) (sgn εA A) → Z} (hα : Function.Surjective α) {ω₁ : WRep (sgn εB B) (sgn εA A)}
    (hω : ∀ h g f, ω₁ (h, g) (fun y => ρ (f (α y))) = fun y => ρ (ω (ofSgn εB B h, ofSgn εA A g) f (α y)))
    {j : P → PolF D (sgn εA A).rank (sgn εB B).rank} (hj : Function.Surjective j)
    {pt₁ : PolF D (sgn εA A).rank (sgn εB B).rank → WO (sgn εB B) (sgn εA A) → ℂ}
    (hpt : ∀ p, pt₁ (j p) = fun y => ρ (pt p (α y)))
    {It₁ : PolF D (sgn εA A).rank (sgn εB B).rank →ₗ[ℂ] SmT MA₁ →ₗ[ℂ] SmT MB₁}
    (hI : ∀ p v, κB (It₁ (j p) v) = It p (κA v)) : IsItW θ MB₁ MA₁ ω₁ pt₁ It₁ := by sorry
