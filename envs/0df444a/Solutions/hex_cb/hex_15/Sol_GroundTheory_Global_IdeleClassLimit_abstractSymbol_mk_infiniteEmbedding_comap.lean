-- Prove2me | solution 1 for GroundTheory.Global.IdeleClassLimit.abstractSymbol_mk_infiniteEmbedding_comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:44:48.951799+00:00
-- url     : https://prove2.me/submissions/9af23702-e6e1-4201-ba4a-3ee3e2f79d78

import Mathlib
import Definitions.hex_82.hex_7c.Def_GroundTheory_GlobalFields_GlobalReciprocity_NormSquare
import Definitions.hex_0c.hex_b8.Def_GroundTheory_GlobalFields_GlobalReciprocity_RealPlacesQuadratic
import Definitions.hex_aa.hex_d7.Def_GroundTheory_GlobalFields_NormResidueSymbol_Functorial
import Definitions.hex_b4.hex_58.Def_GroundTheory_GlobalFields_GlobalReciprocity_RealPlaces
import Theorems.hex_a4.hex_0f.Thm_GroundTheory_Global_IdeleClassLimit_natCard_galFixed_le_two
import Theorems.hex_e1.hex_e7.Thm_GroundTheory_Global_IdeleClassLimit_isMulCommutative_galFixed
import Theorems.hex_fa.hex_09.Thm_GroundTheory_Global_IdeleClassLimit_le_fixedSubfield_sup_maxCyclotomic
import Theorems.hex_4a.hex_e6.Thm_GroundTheory_Global_IdeleClassLimit_isReal_comap_fixedSubfield
import Theorems.hex_13.hex_86.Thm_GroundTheory_Global_IdeleClassLimit_ideleSymbol_infiniteEmbedding_neg_one_ne_one
import Theorems.hex_96.hex_47.Thm_GroundTheory_Global_IdeleClassLimit_abstractSymbol_ideleClassNorm_eq_map
import Theorems.hex_18.hex_61.Thm_GroundTheory_Global_IdeleClassLimit_abstractSymbol_mk_of_natCard_le_two
import Theorems.hex_b4.hex_51.Thm_GroundTheory_Global_ideleNorm_infiniteEmbedding
import Theorems.hex_b5.hex_eb.Thm_GroundTheory_Global_ideleSymbol_infiniteEmbedding
import Theorems.hex_29.hex_6c.Thm_GroundTheory_Global_restrictNormal_restrictScalars_ideleSymbol
import Theorems.hex_59.hex_10.Thm_GroundTheory_Global_restrictScalarsHom_apply
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_6b.hex_d3.Thm_GroundTheory_LocalField_restrictScalarsHom_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.ideleSymbol_infiniteEmbedding
attribute [local simp] GroundTheory.Global.restrictScalarsHom_apply
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.restrictScalarsHom_apply



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IntermediateField
  GroundTheory.LocalField.Abstract IdeleGroup
open scoped GroundTheory.LocalField.Abstract ComplexConjugate NumberField.LiesOver
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.IdeleClassLimit
open FiniteSubfield
variable (K L : FiniteSubfield) [hKL : Fact (K ≤ L)]
  [(L.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal] [IsMulCommutative (L.1 ≃ₐ[K.1] L.1)]
namespace GroundTheory.Global.IdeleClassLimit
theorem _root_.solution {E : FiniteSubfield} [Fact (K ≤ E)] [Fact (L ≤ E)]
    {τ : E.1 ≃ₐ[K.1] E.1} (hτ : τ * τ = 1) {i : E.1} (hi : i * i = -1) (hτi : τ i = -i)
    [(E.1.fixingSubgroup.subgroupOf (fixedSubfield τ).1.fixingSubgroup).Normal]
    {w : InfinitePlace E.1} (hτw : ComplexEmbedding.IsConj w.embedding τ)
    (x : ((w.comap (algebraMap (fixedSubfield τ).1 E.1)).comap
      (algebraMap K.1 (fixedSubfield τ).1)).Completionˣ) :
    abstractSymbol K L (IdeleClassGroup.mk K.1 (infiniteEmbedding ((w.comap
      (algebraMap (fixedSubfield τ).1 E.1)).comap (algebraMap K.1 (fixedSubfield τ).1)) x)) =
      Abelianization.of (infiniteLocalSymbol L.1 ((w.comap (algebraMap (fixedSubfield τ).1 E.1)).comap
        (algebraMap K.1 (fixedSubfield τ).1)) x) := by
  have := isMulCommutative_galFixed hτ hi hτi
  have hu := isReal_comap_fixedSubfield hτw
  have hfin : Module.finrank ((w.comap (algebraMap (fixedSubfield τ).1 E.1)).comap
      (algebraMap K.1 (fixedSubfield τ).1)).Completion
      (w.comap (algebraMap (fixedSubfield τ).1 E.1)).Completion = 1 :=
    (GroundTheory.Global.InfinitePlace.finrank_completion_eq_one_iff _).2
      fun h ↦ not_isComplex_iff_isReal.2 hu h.2
  let y : (w.comap (algebraMap (fixedSubfield τ).1 E.1)).Completionˣ :=
    Units.map (algebraMap ((w.comap (algebraMap (fixedSubfield τ).1 E.1)).comap
      (algebraMap K.1 (fixedSubfield τ).1)).Completion
      (w.comap (algebraMap (fixedSubfield τ).1 E.1)).Completion).toMonoidHom x
  have hny : LocalField.normUnits ((w.comap (algebraMap (fixedSubfield τ).1 E.1)).comap
      (algebraMap K.1 (fixedSubfield τ).1)).Completion
      (w.comap (algebraMap (fixedSubfield τ).1 E.1)).Completion y = x := by
    apply Units.ext
    rw [LocalField.coe_normUnits]
    change Algebra.norm _ (algebraMap _ _ (x : ((w.comap (algebraMap (fixedSubfield τ).1 E.1)).comap
      (algebraMap K.1 (fixedSubfield τ).1)).Completion)) = _
    rw [Algebra.norm_algebraMap, hfin, pow_one]
  have e1 : infiniteEmbedding ((w.comap (algebraMap (fixedSubfield τ).1 E.1)).comap
      (algebraMap K.1 (fixedSubfield τ).1)) x =
      ideleNorm K.1 (fixedSubfield τ).1
        (infiniteEmbedding (w.comap (algebraMap (fixedSubfield τ).1 E.1)) y) := by
    rw [ideleNorm_infiniteEmbedding, hny]
  have hsym := abstractSymbol_mk_of_natCard_le_two (fixedSubfield τ) E
    (natCard_galFixed_le_two hτ hi hτi) (le_fixedSubfield_sup_maxCyclotomic hτ hi hτi)
    (ideleSymbol_infiniteEmbedding_neg_one_ne_one hτ hi hτi hτw)
    (infiniteEmbedding (w.comap (algebraMap (fixedSubfield τ).1 E.1)) y)
  have e2 : IdeleClassGroup.mk K.1 (ideleNorm K.1 (fixedSubfield τ).1
      (infiniteEmbedding (w.comap (algebraMap (fixedSubfield τ).1 E.1)) y)) =
      FiniteSubfield.ideleClassNorm (le_fixedSubfield τ)
        (IdeleClassGroup.mk (fixedSubfield τ).1
          (infiniteEmbedding (w.comap (algebraMap (fixedSubfield τ).1 E.1)) y)) := rfl
  rw [e1, e2, abstractSymbol_ideleClassNorm_eq_map (K' := fixedSubfield τ) (L' := E), hsym,
    Abelianization.map_of, MonoidHom.comp_apply, restrictScalarsHom_apply,
    show ∀ σ : E.1 ≃ₐ[K.1] E.1, AlgEquiv.restrictNormalHom L.1 σ = σ.restrictNormal L.1 from fun _ ↦ rfl,
    restrictNormal_restrictScalars_ideleSymbol, ← e1,
    ideleSymbol_infiniteEmbedding]
end GroundTheory.Global.IdeleClassLimit
