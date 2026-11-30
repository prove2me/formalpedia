-- Prove2me | solution 1 for GlobalTheory.KeyIsoNormal.exists_push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:30:48.925177+00:00
-- url     : https://prove2.me/submissions/a7078d76-db8f-462d-b48a-42adb8969d0e

import Mathlib
import Definitions.hex_1b.hex_02.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_SameObj
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_75.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_LevBasis
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_ba.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyPBId
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_19.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_NormalFormsEqOfKeyDataIsoComplex
import Theorems.hex_31.hex_28.Thm_GlobalTheory_KeyIsoNormal_gm_eq_toStalk
import Theorems.hex_44.hex_5c.Thm_GlobalTheory_KeyIsoNormal_wv_ne_zero
import Theorems.hex_d3.hex_88.Thm_GlobalTheory_KeyIsoNormal_wv_compat
import Theorems.hex_fe.hex_cf.Thm_GlobalTheory_KeyIsoNormal_comp_mul_of_isGrpPullback
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_f8.hex_db.Thm_GlobalTheory_top_le_preimage_iff_mem
import Theorems.hex_3c.hex_ae.Thm_P2M_GlobalTheory_valAt__comp_7a5ff8fa895a
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_a3.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_self
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_c1.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimB_ex_add
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyKa
open GlobalTheory.KeyEq
noncomputable section
open GlobalTheory GlobalTheory.KeyIsoNormal
namespace GlobalTheory.KeyIsoNormal
theorem _root_.solution {A A' : Over (Sp ℂ)} [GrpObj A] [GrpObj A'] {L : LB A.left} {L' : LB A'.left} (hL : L.IsLB)
    (hL' : L'.IsLB) (ψ : A' ⟶ A) (h : IsGrpPullback A' A (𝟙 _) ψ.left) (w : LB.Iso L' (L.pull ψ.left)) (hw : PGen w)
    {g : ℕ} (u' : HolUnif A' L' g) :
    ∃ u : HolUnif A L g, (∀ z, (u.ex z).left = (u'.ex z).left ≫ ψ.left) ∧ u.Λ = u'.Λ ∧
      ∀ j k z, ψ.left ((u'.ex z).left pt) ∈ L.U j → (u'.ex z).left pt ∈ L'.U k →
        u.fr j z = wv w (u'.ex z).left j k * u'.fr k z := by
  have : IsIso ψ.left := h.1.isIso_fst_of_isIso
  have : IsIso ((Over.forget _).map ψ) := this
  have : IsIso ψ := isIso_of_reflects_iso ψ (Over.forget _)
  have hm := fun x y : 𝟙_ (Over (Sp ℂ)) ⟶ A' => comp_mul_of_isGrpPullback ψ h x y
  have h1 : (1 : 𝟙_ (Over (Sp ℂ)) ⟶ A') ≫ ψ = 1 := by
    have := hm 1 1
    rw [_root_.mul_one] at this
    exact mul_eq_left.1 this.symm
  choose K hK using fun z => exists_chart hL' ((u'.ex z).left pt)
  have key : ∀ j k z, ψ.left ((u'.ex z).left pt) ∈ L.U j → (u'.ex z).left pt ∈ L'.U k →
      wv w (u'.ex z).left j (K z) * u'.fr (K z) z = wv w (u'.ex z).left j k * u'.fr k z := fun j k z hj hk => by
    have e := wv_compat hw (u'.ex z).left hj hj (hK z) hk
    have e' : valAt' ((u'.ex z).left ≫ ψ.left) (L.U j ⊓ L.U j) (L.g j j).val = 1 := by
      apply toStalk.injective
      rw [← gm_eq_toStalk _ (L.U j ⊓ L.U j) ⟨hj, hj⟩, gm_self hL ((u'.ex z).left ≫ ψ.left) pt hj, map_one, Units.val_one]
    rw [e', _root_.one_mul] at e
    rw [u'.fr_compat (K z) k z ((top_le_preimage_iff_mem _ _).2 ⟨hK z, hk⟩), ← _root_.mul_assoc, e]
  have mem : ∀ (U : A.left.Opens) z, ⊤ ≤ (u'.ex z ≫ ψ).left ⁻¹ᵁ U → ψ.left ((u'.ex z).left pt) ∈ U :=
    fun U z hz => (top_le_preimage_iff_mem _ _).1 hz
  refine ⟨
    { ex := fun z => u'.ex z ≫ ψ
      ex_add := fun z z' => by rw [u'.ex_add, hm]
      ex_onto := fun p => (u'.ex_onto (p ≫ inv ψ)).imp fun z hz => by simp [hz]
      Λ := u'.Λ
      ker := fun z => by rw [← u'.ker, ← h1, cancel_mono]
      discrete := u'.discrete
      full := u'.full
      hol := fun U f => by
        have := u'.hol (ψ.left ⁻¹ᵁ U) ((ψ.left.app U).hom f)
        simp only [valAt'_comp] at this
        exact this
      fr := fun j z => wv w (u'.ex z).left j (K z) * u'.fr (K z) z
      fr_hol := fun j z hz => ?_
      fr_ne := fun j z hz => mul_ne_zero (wv_ne_zero w _ (mem _ _ hz) (hK z))
        (u'.fr_ne _ _ ((top_le_preimage_iff_mem _ _).2 (hK z)))
      fr_compat := fun j j' z hz => ?_ }, fun _ => rfl, rfl, key⟩
  · obtain ⟨ho, hd⟩ := u'.hol ((L.pull ψ.left).U (fun _ => j) ⊓ L'.U (K z)) (w.s (fun _ => j, K z)).val
    have hn := ho.mem_nhds ((top_le_preimage_iff_mem _ _).2 ⟨mem_pull.2 (mem _ _ hz), hK z⟩)
    have hn' := (u'.hol (L'.U (K z)) 0).1.mem_nhds ((top_le_preimage_iff_mem _ _).2 (hK z))
    refine (((hd.differentiableAt hn).mul ((u'.fr_hol (K z)).differentiableAt hn')).congr_of_eventuallyEq
      ?_).differentiableWithinAt
    filter_upwards [hn] with y hy
    have hy' := (top_le_preimage_iff_mem _ _).1 hy
    exact key j (K z) y (mem_pull.1 hy'.1) hy'.2
  · have hz' := mem _ _ hz
    have e := wv_compat hw (u'.ex z).left hz'.1 hz'.2 (hK z) (hK z)
    rw [u'.fr_compat (K z) (K z) z ((top_le_preimage_iff_mem _ _).2 ⟨hK z, hK z⟩), ← _root_.mul_assoc, e,
      _root_.mul_assoc, ← u'.fr_compat (K z) (K z) z ((top_le_preimage_iff_mem _ _).2 ⟨hK z, hK z⟩)]
    rfl
end GlobalTheory.KeyIsoNormal
