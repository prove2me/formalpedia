-- Prove2me | solution 1 for GlobalTheory.ConjLiftUnique.exists_kop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T22:25:17.354268+00:00
-- url     : https://prove2.me/submissions/737d353c-eee5-407b-881e-0d1f4d762561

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
import Theorems.hex_e6.hex_5d.Thm_Formalism_IndefR_FWT_kset_uj
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_f6.hex_40.Thm_GlobalTheory_DefLift_eq_top_of_translates
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm
import Theorems.hex_fb.hex_ef.Thm_GlobalTheory_RealWeil_Good_sm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
namespace GlobalTheory.ConjLiftUnique
theorem _root_.solution (h1 : LowSm M) (h2 : GlobalTheory.IndefiniteRowSideFullHecke.HolomorphicLowestType.LowIrr M) (τ : D.what₂.Tau) : FiniteDimensional ℂ (lowT M τ) ∧
    ∃ g : Formalism.REAL.Kset (M.ε τ) → lowT M τ →ₗ[ℂ] lowT M τ,
      (∀ k x, ((g k x : M.sm τ) : M.H τ) = M.σ τ k ((x : M.sm τ) : M.H τ)) ∧ (∀ k x, ‖g k x‖ = ‖x‖) ∧
      ∀ U : Submodule ℂ (lowT M τ), (∀ k, ∀ x ∈ U, g k x ∈ U) → U = ⊥ ∨ U = ⊤ := by
  haveI := (h2 τ).1
  refine ⟨Module.Finite.of_injective (((M.sm τ).subtype ∘ₗ (lowT M τ).subtype).codRestrict
    (lowKSub (M.ε τ) (M.lam τ) (M.σ τ)) fun x => x.2) fun x y h =>
      Subtype.ext (Subtype.ext (by exact congrArg (fun z : lowKSub (M.ε τ) (M.lam τ) (M.σ τ) => (z : M.H τ)) h)), ?_⟩
  let g : Formalism.REAL.Kset (M.ε τ) → lowT M τ →ₗ[ℂ] lowT M τ := fun k =>
    (((M.σ τ k : M.H τ →ₗ[ℂ] M.H τ) ∘ₗ (M.sm τ).subtype ∘ₗ (lowT M τ).subtype).codRestrict (M.sm τ)
      fun x => h1 τ ((h2 τ).2.1 k k.2 _ x.2)).codRestrict (lowT M τ) fun x => (h2 τ).2.1 k k.2 _ x.2
  refine ⟨g, fun _ _ => rfl, fun k x => (M.ds τ).2.2.1.2.1 k (kset_uj k.2) _, fun U hU => ?_⟩
  by_cases h0 : U = ⊥
  · exact Or.inl h0
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  refine Or.inr (GlobalTheory.DefLift.eq_top_of_translates h1 h2 τ U v hv0 fun k hk u hu => ?_)
  have : u = g ⟨k, hk⟩ v := Subtype.ext (Subtype.ext hu)
  exact this ▸ hU _ v hv
end GlobalTheory.ConjLiftUnique
