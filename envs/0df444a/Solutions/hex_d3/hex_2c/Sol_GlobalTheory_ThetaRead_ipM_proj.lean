-- Prove2me | solution 1 for GlobalTheory.ThetaRead.ipM_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:53:57.443483+00:00
-- url     : https://prove2.me/submissions/0ef85f63-bdee-4052-bfdc-40854827674c

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUniqueVec
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_c9.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharacteristicFunctionIntegralApply
import Definitions.hex_13.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SignAtBasePlaceEqEmbedding
import Definitions.hex_06.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsMultIPOfModel
import Definitions.hex_1f.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PrimeToHostCore
import Definitions.hex_0a.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EasyInputs
import Definitions.hex_ed.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GEqTie
import Definitions.hex_54.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftAutomorphicForm
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_b5.hex_5e.Thm_GlobalTheory_LiftLower_e_projH
import Theorems.hex_58.hex_2f.Thm_GlobalTheory_LiftScalarL_adjoint_eH
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_d9.hex_e4.Thm_GlobalTheory_Mem_EasyInputs_dimOK
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_bf.hex_c6.Thm_P2M_GlobalTheory_LiftLower_IsMultIP__b0e8cc52edcc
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.ThetaRead
open MeasureTheory Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.RecTie
  Formalism.IndefR.Lev Formalism.IndefR.Datum GlobalTheory.ThetaTri
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
namespace GlobalTheory.ThetaRead
theorem _root_.solution (hM : R.IsModels) (hX : ∀ χ ∈ A.X, IsAbsIrrChar χ) (i : Fin D.R.m) {S U : MMap (R.MW i (sg0 D A))}
    (hS : S ∈ R.Wall i (sg0 D A)) (hU : U ∈ R.Wall i (sg0 D A)) (hfix : ∀ v, R.eWf i (sg0 D A) (S v) = S v) :
    ipM (R.MW i (sg0 D A)) (R.νW i) (R.fdW i) S (postOn _ (R.eWf i (sg0 D A)) U) =
      ipM (R.MW i (sg0 D A)) (R.νW i) (R.fdW i) S U ∧
    ∃ c, IsMultIP (R.MW i (sg0 D A)) (R.νW i) (R.fdW i) S U c := by
  obtain ⟨hinj, hr, hip⟩ := hM.HW i (sg0 D A)
  obtain ⟨a, rfl⟩ : S ∈ LinearMap.range (R.HW i (sg0 D A)).e := hr ▸ hS
  obtain ⟨b, rfl⟩ : U ∈ LinearMap.range (R.HW i (sg0 D A)).e := hr ▸ hU
  refine ⟨?_, GlobalTheory.LiftLower.IsMultIP₂ (R.HW i (sg0 D A)) hip a b⟩
  have he : ∀ x, (R.HW i (sg0 D A)).e (GlobalTheory.Hk3.eH R i x) = postOn _ (R.eWf i (sg0 D A)) ((R.HW i (sg0 D A)).e x) :=
    fun x => GlobalTheory.LiftLower.e_projH hM.gW i (sg0 D A) x
  have ha : GlobalTheory.Hk3.eH R i a = a := by
    apply hinj
    rw [he]
    exact MultilinearMap.ext fun v => hfix v
  have h1 : ⟪a, GlobalTheory.Hk3.eH R i b⟫_ℂ = ⟪a, b⟫_ℂ := by
    rw [← LinearMap.adjoint_inner_left, GlobalTheory.LiftScalarL.adjoint_eH R hM hX i, ha]
  rw [hip, hip, he] at h1
  have hN : (∏ ρ, ((dimK _ _ (kapAt (Wc D i) (sg0 D A) ρ) : ℚ) : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun ρ _ => by exact_mod_cast (GlobalTheory.Mem.EasyInputs.dimOK D i (sg0 D A) ρ).ne'
  exact mul_left_cancel₀ hN h1
end GlobalTheory.ThetaRead
