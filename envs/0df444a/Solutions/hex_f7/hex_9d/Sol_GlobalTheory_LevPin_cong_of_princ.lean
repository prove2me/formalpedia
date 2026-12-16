-- Prove2me | solution 1 for GlobalTheory.LevPin.cong_of_princ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:11:40.463728+00:00
-- url     : https://prove2.me/submissions/406be53b-4b0e-414d-b8f5-caa7bc8aa80c

import Mathlib
import Definitions.hex_61.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormsOver
import Definitions.hex_04.hex_c4.Def_Formalism_LocalToGlobal_LatticeGeometry_GeoTiedP
import Definitions.hex_fa.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VarietyWithModels
import Definitions.hex_5a.hex_af.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordProportionality_1c657ce3df292e7e
import Definitions.hex_f8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivComp
import Definitions.hex_90.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniformisationDictionaryCharacterLaws
import Definitions.hex_88.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsComponentLatticeMarkingAdelic
import Definitions.hex_c0.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MarkingComponentUniqueFrameUniqueArithmeticGroup
import Definitions.hex_03.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DictIsUnifOfMarkingRuleDictionary
import Definitions.hex_43.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MarkingRuleTranslateStable
import Definitions.hex_77.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemLevelKOfSameMarkAndFrame
import Definitions.hex_02.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemberDictionaryFramesOrthonormalUnit
import Definitions.hex_0b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPrincipalLevelSubgroupOpen
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
import Definitions.hex_4e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemStabGLAdeleIff
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_c1.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyEquivClassSet
import Theorems.hex_0f.hex_f5.Thm_GlobalTheory_LevPin_exists_nsmul_eq
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_3e.hex_6e.Thm_GlobalTheory_ThetaReal_exists_nsmul_eq
import Theorems.hex_56.hex_56.Thm_GlobalTheory_TorusExt_exists_nsmul_eq
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.TrueGeo GlobalTheory.ShFam Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Member
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.LevPin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Formalism.UG GlobalTheory.LatticeStabLocal Formalism.L2.Herm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
  (Λ : Submodule (𝓞 E) (Fin n → E))
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
namespace GlobalTheory.LevPin
theorem _root_.solution {v : HeightOneSpectrum (𝓞 F)} {x : Matrix (Fin n) (Fin n) (E ⊗[F] v.adicCompletion F)} {a b : ℕ}
    (hb : ((b : ℕ) : 𝓞 F) ∉ v.asIdeal)
    (h : ∀ y ∈ locL v Λ, ∃ z ∈ locL v Λ, x *ᵥ y - y = (a : E ⊗[F] v.adicCompletion F) • z) :
    ∀ y ∈ locL v Λ, ∃ w ∈ locL v Λ, x *ᵥ y - y = (a * b) • w := by
  intro y hy
  obtain ⟨z, hz, e⟩ := h y hy
  obtain ⟨w, hw, rfl⟩ := exists_nsmul_eq Λ hb hz
  refine ⟨w, hw, ?_⟩
  rw [e, mul_nsmul', Nat.cast_smul_eq_nsmul]
end GlobalTheory.LevPin
