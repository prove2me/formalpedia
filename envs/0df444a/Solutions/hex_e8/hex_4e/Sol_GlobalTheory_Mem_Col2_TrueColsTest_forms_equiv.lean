-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TrueColsTest.forms_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:10:46.793832+00:00
-- url     : https://prove2.me/submissions/32cd4a6e-ae9f-41f1-9efb-ab4814137d28

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_f9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LawsAll
import Definitions.hex_96.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnChainsSatisfyConditions
import Definitions.hex_7b.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDataOkOfTrueColumnChoices
import Definitions.hex_45.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnsPeriodMapDatumOkAndOverLevelPrime
import Definitions.hex_32.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassesBijectiveSameDeco
import Definitions.hex_74.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassSumPosHerm
import Definitions.hex_42.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPreHasLetters
import Definitions.hex_07.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpacesNormHasFrame
import Definitions.hex_25.hex_75.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsHypJetsAll
import Definitions.hex_13.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ModelLamPDef
import Definitions.hex_db.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdelicPointDecoratedLatticeAllTwists
import Definitions.hex_b3.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryDiagonalBasePointLevelPrime
import Definitions.hex_93.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsOkPins
import Theorems.hex_d8.hex_00.Thm_GlobalTheory_Mem_Col2_TrueColsTest_mem_formsK
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2
  GlobalTheory.Mem.Col2.TC Matrix
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TrueColsTest
attribute [local instance] GlobalTheory.Mem.Col2.starE
variable {B : Base} {X : PreX B.toPre} {I : TC B X}
variable {E K ι : Type} [Field E] [NumberField E] [StarRing E] [Field K] [NumberField K] [StarRing K] [Fintype ι] {n : ℕ}
  (emb : ι → E →+* K) (σ : K →+* ℂ) (lam : ι → DomWeight n)
namespace GlobalTheory.Mem.Col2.TrueColsTest
theorem _root_.solution (S S' : GStep E K n) (hS : S.Free) (hS' : S'.Free) (hF : (S.fam emb lam).Ok) (hF' : (S'.fam emb lam).Ok)
    (e0 : S.Cl ≃ S'.Cl) (hL : ∀ c, S'.Lsh _ (S'.rep (e0 c)) = S.Lsh _ (S.rep c)) :
    ∃ e : (S.hlat emb lam hF).V ≃ₗ[K] (S'.hlat emb lam hF').V,
      (∀ x, x ∈ (S.hlat emb lam hF).L ↔ e x ∈ (S'.hlat emb lam hF').L) ∧
        ∀ x, S'.embF emb σ lam hF' (e x) = fun c => S.embF emb σ lam hF x (e0.symm c) := by
  let e : S.FormsK emb lam hF ≃ₗ[K] S'.FormsK emb lam hF' :=
    { toFun := fun x => ⟨fun c => x.1 (e0.symm c), mem_formsK emb lam S' hS' hF' _⟩
      invFun := fun x => ⟨fun c => x.1 (e0 c), mem_formsK emb lam S hS hF _⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => Subtype.ext (funext fun c => congrArg x.1 (e0.symm_apply_apply c))
      right_inv := fun x => Subtype.ext (funext fun c => congrArg x.1 (e0.apply_symm_apply c)) }
  refine ⟨e, fun x => ?_, fun x => rfl⟩
  show (∀ c, x.1 c ∈ delAtr emb lam (S.Lsh _ (S.rep c))) ↔ ∀ c, x.1 (e0.symm c) ∈ delAtr emb lam (S'.Lsh _ (S'.rep c))
  rw [← e0.forall_congr_right]
  refine forall_congr' fun c => ?_
  rw [e0.symm_apply_apply, hL]
end GlobalTheory.Mem.Col2.TrueColsTest
