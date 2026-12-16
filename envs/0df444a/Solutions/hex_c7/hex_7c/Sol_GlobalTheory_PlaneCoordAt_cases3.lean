-- Prove2me | solution 1 for GlobalTheory.PlaneCoordAt.cases3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:50:42.346069+00:00
-- url     : https://prove2.me/submissions/4a0f564d-8bf5-4760-827a-21ec7384a921

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocFieldFv
import Definitions.hex_df.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedLocalInducedSpaceIsoStatement
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_4b.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryMatrixSurjectiveStatement
import Definitions.hex_34.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceCharacterComponentSmoothUnitaryConductStatement
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_52.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitHomVal
import Definitions.hex_3d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetSplitCoordGammaStatement
import Definitions.hex_09.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalOfGammaStabilizerStatement
import Definitions.hex_3d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingGammaStabilizerUniqueStatement
import Definitions.hex_b9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitBasisGramLocalFormStatement
import Definitions.hex_36.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawIdentityConfigAFirst
import Theorems.hex_a9.hex_18.Thm_GlobalTheory_PlaneCoordAt_index_eq_first_of_fst_zero
import Theorems.hex_1b.hex_5f.Thm_GlobalTheory_PlaneCoordAt_index_eq_last_of_fst_two
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL
open GlobalTheory.SplitCoord GlobalTheory.EmbChart GlobalTheory.UnitaryInjAtPlace
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.PlaneCoordAt
variable {R : Type} [Field R] {m n : ℕ} (e : Ix m ≃ Fin n)
namespace GlobalTheory.PlaneCoordAt
theorem _root_.solution (a : Ix m) : a = i0 ∨ (∃ k, a = i1 k) ∨ a = i2 := by
  rcases a with ⟨⟨a, ha⟩, k⟩
  match a, ha, k with
  | 0, _, k => exact Or.inl (index_eq_first_of_fst_zero _ rfl)
  | 1, _, k => exact Or.inr (Or.inl ⟨k, rfl⟩)
  | 2, _, k => exact Or.inr (Or.inr (index_eq_last_of_fst_two _ rfl))
end GlobalTheory.PlaneCoordAt
