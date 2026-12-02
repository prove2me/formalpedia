-- Prove2me | solution 1 for GlobalTheory.EtC.RowVanish.rowD_dcl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T15:05:49.851749+00:00
-- url     : https://prove2.me/submissions/824274c8-f63b-47dd-9df6-703764133688

import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_c4.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimplicialCochainClassesBasicProperties
import Definitions.hex_06.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiscreteSpaceCocycleVanishingPos
import Definitions.hex_7b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CohomologyComplexOfSheafCocycleClassProperties
import Definitions.hex_27.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafBasicProperti
import Definitions.hex_2b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceCohomologyEqZeroOfSimplicialRowExact
import Theorems.hex_67.hex_32.Thm_GlobalTheory_EtC_RowVanish_dcl_sum_zsmul
import Theorems.hex_f6.hex_db.Thm_GlobalTheory_EtC_RowVanish_pull_dcl
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.GmStep
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.RowVanish
open GlobalTheory.EtC.ClsBasic GlobalTheory.EtC.HCElements
variable {R : Type} [CommRing R] {F : Shv R}
namespace GlobalTheory.EtC.RowVanish
theorem _root_.solution (E : Spc) (s : ℤ) (p : ℕ) (t : (free R).obj (E.obj (op ⦋p⦌)) ⟶ (res R F).X s) (ht) (h) :
    rowD R E F s p (dcl _ s t ht) =
      dcl _ s ((∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • (free R).map (E.δ i)) ≫ t) h := by
  have hi : ∀ i : Fin (p + 2), ((free R).map (E.δ i) ≫ t) ≫ (res R F).d s (s + 1) = 0 := fun i => by
    rw [Category.assoc, ht, comp_zero]
  calc rowD R E F s p (dcl _ s t ht)
      = ∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) • dcl _ s ((free R).map (E.δ i) ≫ t) (hi i) := by
        simp only [rowD, AddMonoidHom.finset_sum_apply, AddMonoidHom.smul_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pull_dcl]
    _ = dcl _ s (∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) • ((free R).map (E.δ i) ≫ t))
          (by simp [Preadditive.sum_comp, hi]) := dcl_sum_zsmul _ s _ _ _ hi _
    _ = _ := by
        congr 1
        simp [Preadditive.sum_comp]
end GlobalTheory.EtC.RowVanish
