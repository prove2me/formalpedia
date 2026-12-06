-- Prove2me | Theorems.hex_34.hex_e2.Thm_GlobalTheory_ConjLiftUnique_exists_isometry
-- name    : GlobalTheory.ConjLiftUnique.exists_isometry
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T22:25:23.735479+00:00
-- url     : https://prove2.me/theorems/34e231f4-df31-5a29-aaee-10fd0c9c7a20
-- title:
--   Conj Lift Unique: exists isometry
-- statement:
--   The Conj Lift Unique construction uses the exists isometry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftUniqueUpToUnit.lean#L285-L319
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftUniqueUpToUnit.lean#L285-L319

import Mathlib
import Definitions.hex_ee.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsExistRow
import Definitions.hex_aa.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormEqMulInner
import Definitions.hex_75.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolShapeOfOverK
import Definitions.hex_8b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPureTensorO
import Definitions.hex_84.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjFormsRescale
import Definitions.hex_72.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumUniqueOnThetaFunctions
import Definitions.hex_99.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMulConjSelf
import Definitions.hex_96.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemClosureUnitary
import Definitions.hex_5a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsFockVacAtOfIsThetaAt
import Definitions.hex_98.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryRealPointsActFockSubstitution
import Definitions.hex_dc.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VacuumUniqueAll
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_4d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsNormaliseMeanSquareOfCocompact
import Definitions.hex_ea.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftUniqueUpToUnit
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_34.hex_a0.Thm_GlobalTheory_SelfDualClasses_exists_isometry
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT
open GlobalTheory.IndefiniteRowSideFullHecke.WeilGramSignature
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.GalLift
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ConjLiftUnique
open Matrix Formalism.MainNotions.S
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {V W : HSp D} {χV χW : (AE D)ˣ →* Circle}
  {ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)} {S : D.what₂.Tau → SPar} {M : DSModel W S}

theorem GlobalTheory.ConjLiftUnique.exists_isometry {K X ι : Type} [Field K] [AddCommGroup X] [Module K X] [Finite ι] (bX : Module.Basis ι K X)
    {σ : K →+* ℂ} {c c' : CoefA V} (hc : c.Is) (hc' : c'.Is) (c₁ : X →ₛₗ[σ] c.W) (c₁' : X →ₛₗ[σ] c'.W)
    (i1 : LinearIndependent ℂ fun a => c₁ (bX a)) (s1 : Submodule.span ℂ (Set.range fun a => c₁ (bX a)) = ⊤)
    (i2 : LinearIndependent ℂ fun a => c₁' (bX a)) (s2 : Submodule.span ℂ (Set.range fun a => c₁' (bX a)) = ⊤)
    (hp : ∀ a b, ⟪c₁' (bX a), c₁' (bX b)⟫_ℂ = ⟪c₁ (bX a), c₁ (bX b)⟫_ℂ)
    (hr : ∀ γ ∈ GQ V, ∃ r : X → X, (∀ v, c₁ (r v) = c.ρ γ (c₁ v)) ∧ ∀ v, c₁' (r v) = c'.ρ γ (c₁' v)) :
    ∃ Φ : c.W ≃ₗ[ℂ] c'.W, (∀ v, Φ (c₁ v) = c₁' v) ∧ (∀ x, ‖Φ x‖ = ‖x‖) ∧ ∀ h x, Φ (c.ρ h x) = c'.ρ h (Φ x) := by sorry
