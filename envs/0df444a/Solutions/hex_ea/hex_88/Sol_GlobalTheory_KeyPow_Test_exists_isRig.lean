-- Prove2me | solution 1 for GlobalTheory.KeyPow.Test.exists_isRig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:18:04.269685+00:00
-- url     : https://prove2.me/submissions/1019729b-00d9-4a7e-9d55-e709b36299ec

import Mathlib
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_85.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsDiffSumSmulOfIsLieComb
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_8f.hex_ef.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_IsLocalModelOfIntegral
import Theorems.hex_da.hex_f3.Thm_GlobalTheory_KeyPow_Test_fn_point_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_10.hex_f4.Thm_GlobalTheory_top_le_preimage_inf
import Theorems.hex_3c.hex_ae.Thm_P2M_GlobalTheory_valAt__comp_7a5ff8fa895a
import Theorems.hex_28.hex_19.Thm_P2M_GlobalTheory_valAt__constFn_1b31686fad50
import Theorems.hex_5e.hex_d2.Thm_P2M_GlobalTheory_valAt__map_238ef0722272
import Theorems.hex_3f.hex_06.Thm_P2M_GlobalTheory_valAt__mul_dca2439ccec2
import Theorems.hex_36.hex_3f.Thm_P2M_GlobalTheory_valAt__res_db2aea6d876c
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyPow GlobalTheory.KeyPow.Test
namespace GlobalTheory.KeyPow.Test
theorem _root_.solution {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ} (u : HolUnif A L g) :
    ∃ rig : LB.Gen (L.pull (eSec A)), rig.IsGen ∧ u.IsRig rig := by
  classical
  have h0 : (u.ex 0).left = eSec A := by
    rw [(u.ker 0).2 u.Λ.zero_mem]
    change (toUnit _ ≫ η[A]).left = η[A].left
    rw [toUnit_unit, Category.id_comp]
  have hm : ∀ j : (L.pull (eSec A)).ι, ⊤ ≤ (L.pull (eSec A)).U j → ⊤ ≤ (u.ex 0).left ⁻¹ᵁ L.U (j PUnit.unit) :=
    fun j hj y hy => by rw [h0]; exact Set.mem_iInter.1 (hj hy) PUnit.unit
  let c : (L.pull (eSec A)).ι → ℂˣ := fun j =>
    if hj : ⊤ ≤ (L.pull (eSec A)).U j then Units.mk0 _ (u.fr_ne _ 0 (hm j hj)) else 1
  let k : ∀ U : (Sp ℂ).Opens, ℂ →+* Γ(Sp ℂ, U) := fun U =>
    ((𝟙 (Sp ℂ) : Sp ℂ ⟶ Sp ℂ).appLE ⊤ U (fun _ _ => trivial)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
  have hk : ∀ (j) (hj : ⊤ ≤ (L.pull (eSec A)).U j),
      valAt' (𝟙 (Sp ℂ)) ((L.pull (eSec A)).U j) (k _ (c j)) = u.fr (j PUnit.unit) 0 := fun j hj => by
    refine (valAt'_constFn (𝟙 _) (𝟙 _) (Category.id_comp _) ((L.pull (eSec A)).U j) (c j) (fun y hy => hj hy)).trans ?_
    simp only [c, dif_pos hj, Units.val_mk0]
  refine ⟨⟨fun j => Units.map (k ((L.pull (eSec A)).U j)).toMonoidHom (c j)⟩, fun i j => Units.ext (fn_point_ext _ _ _ fun hV => ?_),
    fun j hj => (hk j hj).symm⟩
  have hi : ⊤ ≤ (L.pull (eSec A)).U i := hV.trans inf_le_left
  have hj : ⊤ ≤ (L.pull (eSec A)).U j := hV.trans inf_le_right
  rw [Units.val_mul, valAt'_mul]
  have hV' : ⊤ ≤ (𝟙 (Sp ℂ) : Sp ℂ ⟶ Sp ℂ) ⁻¹ᵁ ((L.pull (eSec A)).U i ⊓ (L.pull (eSec A)).U j) := fun y hy => hV hy
  refine ((valAt'_res (𝟙 _) inf_le_left _ hV').trans (hk i hi)).trans (Eq.trans ?_ (congrArg _
    ((valAt'_res (𝟙 _) inf_le_right _ hV').trans (hk j hj)).symm))
  rw [u.fr_compat _ (j PUnit.unit) 0 ((top_le_preimage_inf _ _ _).2 ⟨hm i hi, hm j hj⟩)]
  congr 1
  have gg : (L.pull (eSec A)).g i j = res (le_inf (inf_le_left.trans (LB.wchart_le L (fun _ : PUnit => eSec A) i PUnit.unit))
      (inf_le_right.trans (LB.wchart_le L (fun _ : PUnit => eSec A) j PUnit.unit)))
      (pullU (eSec A) _ (L.g (i PUnit.unit) (j PUnit.unit))) :=
    (Fintype.prod_unique (fun k : PUnit => (res (le_inf (inf_le_left.trans (LB.wchart_le L (fun _ : PUnit => eSec A) i k))
      (inf_le_right.trans (LB.wchart_le L (fun _ : PUnit => eSec A) j k)))
      (pullU (eSec A) _ (L.g (i k) (j k)))) ^ (1 : ℤ))).trans (zpow_one _)
  rw [gg]
  refine Eq.symm ((valAt'_map (𝟙 _) _ _ hV').trans ((valAt'_comp (𝟙 _) (eSec A) (L.U (i PUnit.unit) ⊓ L.U (j PUnit.unit))
    (L.g (i PUnit.unit) (j PUnit.unit)).val).trans ?_))
  rw [h0]
  rfl
end GlobalTheory.KeyPow.Test
