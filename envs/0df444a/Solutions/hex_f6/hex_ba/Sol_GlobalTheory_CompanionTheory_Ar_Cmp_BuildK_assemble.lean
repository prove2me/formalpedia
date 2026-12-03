-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cmp.BuildK.assemble
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:34:58.40383+00:00
-- url     : https://prove2.me/submissions/ff682df5-f776-45ee-a709-f1b7836e1a3d

import Mathlib
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_7d.hex_bb.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInhab
import Definitions.hex_b9.hex_67.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BlockExtensionArithVar
import Definitions.hex_8e.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LineIsomorphismGroupoidLawsStatement
import Definitions.hex_a6.hex_85.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LineIsomorphismDefectFunctionStatement
import Definitions.hex_fd.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BlockJoinInclusionsCompatStatement
import Definitions.hex_0f.hex_69.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BlockPullbackHermLineStatement
import Definitions.hex_e8.hex_ec.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_RCombine
import Definitions.hex_15.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionCoversComplexPointsStatement
import Definitions.hex_14.hex_58.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_DenseNonvan
import Definitions.hex_02.hex_08.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_CmpBuild
import Theorems.hex_b7.hex_09.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_BuildK_evC_rename
import Theorems.hex_03.hex_77.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_BuildK_evC_mul
import Theorems.hex_f1.hex_70.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_BuildK_isMultiHomog_rename
import Theorems.hex_3c.hex_13.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_BuildK_side
import Theorems.hex_27.hex_28.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_BuildK_evC_bdry
import Theorems.hex_4f.hex_76.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_BuildK_exists_pair
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_c8.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_degree
import Theorems.hex_5f.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_pullback
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_d7.hex_04.Thm_GlobalTheory_T_block_join_inclusions_compat
import Theorems.hex_d9.hex_40.Thm_GlobalTheory_T_block_pullback_herm_line
import Theorems.hex_d3.hex_c8.Thm_GlobalTheory_T_line_isomorphism_defect_function
import Theorems.hex_da.hex_6f.Thm_GlobalTheory_T_line_isomorphism_groupoid_laws
import Theorems.hex_5b.hex_09.Thm_GlobalTheory_T_log_resolution_covers_complex_points
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_3a.hex_d8.Thm_GroundTheory_Automorphic_HermitianForm_equivOfIsometry_apply
import Theorems.hex_52.hex_ac.Thm_GroundTheory_Automorphic_HermitianForm_restrict_apply
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_a0.hex_42.Thm_GroundTheory_Automorphic_finiteAdeleUnitaryEquiv_apply
import Theorems.hex_76.hex_44.Thm_GroundTheory_Automorphic_matrixCoords_zero
import Theorems.hex_78.hex_8f.Thm_GroundTheory_Automorphic_unitaryPiEquiv_apply
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_35.hex_29.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_isMultiHomog_rename_fd9a6cb3fd55
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_5f.hex_f7.Thm_PositivityTheory_UnitarySelfGeneration_IDef_exists_pair
import Theorems.hex_cb.hex_5b.Thm_PositivityTheory_UnitarySelfGeneration_r_combine
import Theorems.hex_90.hex_84.Thm_ReciprocityTheory_AnForm_M_holoMap_id
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_8f.hex_39.Thm_ReciprocityTheory_AnForm_M_isDegreeOff_id
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] GroundTheory.Automorphic.HermitianForm.equivOfIsometry_apply
attribute [local simp] GroundTheory.Automorphic.HermitianForm.restrict_apply
attribute [local simp] GroundTheory.Automorphic.conj_conj
attribute [local simp] GroundTheory.Automorphic.finiteAdeleUnitaryEquiv_apply
attribute [local simp] GroundTheory.Automorphic.matrixCoords_zero
attribute [local simp] GroundTheory.Automorphic.unitaryPiEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.BuildK
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.PB Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K₁ : Type} [Fintype K₁] {ι₁ : K₁ → Type} [∀ k, Fintype (ι₁ k)]
  {K₂ : Type} [Fintype K₂] {ι₂ : K₂ → Type} [∀ k, Fintype (ι₂ k)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]
namespace GlobalTheory.CompanionTheory.Ar.Cmp.BuildK
theorem _root_.solution (hPB : PullbackStatement) {κ₁ : K₁ → K} {v₁ : (Σ k, ι₁ k) → Σ k, ι k} {κ₂ : K₂ → K}
    {v₂ : (Σ k, ι₂ k) → Σ k, ι k} {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω} {D : ℕ} {σ : Type} [Fintype σ]
    {S₁ S₂ : AnSys D σ} (Re₁ : Realis S₁ (mCoordIdeal (y ∘ v₁))) (Re₂ : Realis S₂ (mCoordIdeal (y ∘ v₂)))
    {β : MRing ι} (hb₁ : IsBlockMap κ₁ v₁) (hb₂ : IsBlockMap κ₂ v₂) (har : IsArithVar (mCoordIdeal y) (D + 1))
    (alg₁ : AlgOver Re₁) (alg₂ : AlgOver Re₂)
    (hS : ∀ a, SameSing Re₁ Re₂ (mCoordIdeal y) κ₁ v₁ κ₂ v₂ β a a)
    {γ₁ : MRing ι₁} {c₁ : K₁ → ℕ} (hγ₁ : IsMultiHomog γ₁ c₁)
    (hz₁ : ∀ x, Re₁.π x ∈ bdry S₁.s → evC (Re₁.R.lift x x) γ₁ = 0)
    {γ₂ : MRing ι₂} {c₂ : K₂ → ℕ} (hγ₂ : IsMultiHomog γ₂ c₂)
    (hz₂ : ∀ x, Re₂.π x ∈ bdry S₂.s → evC (Re₂.R.lift x x) γ₂ = 0)
    {B : MRing ι} (hBdef : B = β * rename v₁ γ₁ * rename v₂ γ₂) {b : K → ℕ} (hB : IsMultiHomog B b)
    (hBn : B ∉ mCoordIdeal y)
    {κ : K → K'} {v : (Σ k, ι k) → Σ k, ι' k} {y' : (Σ k, ι' k) → Ω} {J : Ideal (MRing ι')}
    (R : AnLogRes (mCoordIdeal y') J D) (Amp : HermLine ι') (hb : IsBlockMap κ v) (hy : y' ∘ v = y)
    (har' : IsArithVar (mCoordIdeal y') (D + 1)) (hpot : IsPotential R.A (potOf R Amp))
    (hpos : IsPosPot R.A (potOf R Amp))
    (hbad : ∀ z ∈ mcPts (mCoordIdeal y'), evC z (rename v B) = 0 → z ∈ mcPts J) :
    ∃ (S : AnSys D (σ ⊕ σ)) (Re : Realis S (mCoordIdeal y')) (f g : σ → MRing ι') (d : σ → S.X → ℝ),
      Re.deg = 1 ∧ S.t₀ ≤ S₁.t₀ ∧ S.t₀ ≤ S₂.t₀ ∧
      (∀ a t, IsPullHerm (κ ∘ κ₁) (v ∘ v₁) (Re₁.line a t) (Re.line (Sum.inl a) t) ∧
        IsPullHerm (κ ∘ κ₂) (v ∘ v₂) (Re₂.line a t) (Re.line (Sum.inr a) t)) ∧
      (∀ a, IsLineIso (mCoordIdeal y') (Re.ref (Sum.inl a)).a (Re.ref (Sum.inr a)).a (f a) (g a)) ∧
      (∀ a, S.A.Smooth (d a)) ∧
      (∀ a, ∀ x ∈ S.open', S.ph (Sum.inl a) x = S.ph (Sum.inr a) x + d a x) ∧
      ∀ a x, ∀ u w : MRing ι', u * f a - w * g a ∈ mCoordIdeal y' → evC (Re.R.lift x x) u ≠ 0 →
        d a (Re.π x) = Real.log (‖evC (Re.R.lift x x) w‖ / ‖evC (Re.R.lift x x) u‖ *
          (Re.ref (Sum.inr a)).h (Re.R.lift x x) / (Re.ref (Sum.inl a)).h (Re.R.lift x x)) := by
  have hjb := GlobalTheory.T.block_join_inclusions_compat
  have e₀ : imageZ v (mCoordIdeal y') = mCoordIdeal y := by
    rw [hjb.2.1 K ι K' ι' κ v Ω y' hb, hy]
  have hc₁ : IsBlockMap (κ ∘ κ₁) (v ∘ v₁) := (hjb.2.2 K₁ ι₁ K ι K' ι' κ₁ v₁ κ v hb₁ hb).1
  have hc₂ : IsBlockMap (κ ∘ κ₂) (v ∘ v₂) := (hjb.2.2 K₂ ι₂ K ι K' ι' κ₂ v₂ κ v hb₂ hb).1
  have e₁ : imageZ (v ∘ v₁) (mCoordIdeal y') = mCoordIdeal (y ∘ v₁) := by
    rw [hjb.2.1 K₁ ι₁ K' ι' (κ ∘ κ₁) (v ∘ v₁) Ω y' hc₁, ← hy]
    rfl
  have e₂ : imageZ (v ∘ v₂) (mCoordIdeal y') = mCoordIdeal (y ∘ v₂) := by
    rw [hjb.2.1 K₂ ι₂ K' ι' (κ ∘ κ₂) (v ∘ v₂) Ω y' hc₂, ← hy]
    rfl
  obtain ⟨π₁, h₁, l₁, p₁, q₁⟩ := side hc₁ Re₁ e₁ R har' alg₁
  obtain ⟨π₂, h₂, l₂, p₂, q₂⟩ := side hc₂ Re₂ e₂ R har' alg₂
  have hB0 : ∀ z, evC z (rename v B) = evC (fun p => z (v p)) β * evC z (rename (v ∘ v₁) γ₁) *
      evC z (rename (v ∘ v₂) γ₂) := by
    intro z
    rw [hBdef, evC_rename, evC_mul, evC_mul, evC_rename (v ∘ v₁), evC_rename (v ∘ v₂), evC_rename v₁,
      evC_rename v₂]
    rfl
  have hbd₁ : ∀ x, π₁ x ∈ bdry S₁.s → evC (R.lift x x) (rename v B) = 0 := fun x hx => by
    rw [hB0, evC_bdry hc₁ Re₁ e₁ R l₁ hγ₁ hz₁ x hx]
    simp
  have hbd₂ : ∀ x, π₂ x ∈ bdry S₂.s → evC (R.lift x x) (rename v B) = 0 := fun x hx => by
    rw [hB0, evC_bdry hc₂ Re₂ e₂ R l₂ hγ₂ hz₂ x hx]
    simp
  have hBn' : rename v B ∉ mCoordIdeal y' := fun h => hBn (e₀ ▸ h)
  obtain ⟨L, s, nb, m, W, C₅, C, t₀, hL, hsec, hsnc, hnorm, hbd, ht₁, ht₂, hm₁, hm₂⟩ :=
    PositivityTheory.UnitarySelfGeneration.r_combine hPB K' ι' _ J D R Amp (rename v B) _ σ S₁ S₂ π₁ π₂ h₁ h₂ hpot hpos
      (isMultiHomog_rename hb hB) hBn' hbad (fun x hx => hbd₁ x hx) (fun x hx => hbd₂ x hx)
  let S : AnSys D (σ ⊕ σ) :=
    { X := R.X, A := R.A, Θ := potOf R Amp, L := L, s := s, nb := nb, m := m, W := W, potΘ := hpot,
      posΘ := hpos, potL := hL, sec := hsec, snc := hsnc, norm_le := hnorm,
      th := Sum.elim (fun a => (S₁.th a).pullback π₁ h₁.1) (fun a => (S₂.th a).pullback π₂ h₂.1),
      ph := Sum.elim (fun a => S₁.ph a ∘ π₁) (fun a => S₂.ph a ∘ π₂),
      phT := Sum.elim (fun a t => S₁.phT a t ∘ π₁) (fun a t => S₂.phT a t ∘ π₂),
      C₅ := C₅, C := C, t₀ := t₀,
      sing := by
        rintro (a | a)
        exacts [(hm₁ a).1, (hm₂ a).1]
      reg := by
        rintro (a | a)
        exacts [(hm₁ a).2.1, (hm₂ a).2.1]
      c2 := by
        rintro (a | a)
        exacts [(hm₁ a).2.2, (hm₂ a).2.2] }
  have hp₁ := GlobalTheory.T.block_pullback_herm_line K₁ ι₁ K' ι' (κ ∘ κ₁) (v ∘ v₁) hc₁
  have hp₂ := GlobalTheory.T.block_pullback_herm_line K₂ ι₂ K' ι' (κ ∘ κ₂) (v ∘ v₂) hc₂
  choose r₁ hr₁ using fun a => (hp₁.1 (Re₁.ref a)).exists
  choose r₂ hr₂ using fun a => (hp₂.1 (Re₂.ref a)).exists
  choose n₁ hn₁ using fun a t => (hp₁.1 (Re₁.line a t)).exists
  choose n₂ hn₂ using fun a t => (hp₂.1 (Re₂.line a t)).exists
  have sm₁ : ∀ a, IsSmoothHerm (r₁ a) := fun a => hp₁.2.1 _ _ (hr₁ a) (Re₁.ref_smooth a)
  have sm₂ : ∀ a, IsSmoothHerm (r₂ a) := fun a => hp₂.2.1 _ _ (hr₂ a) (Re₂.ref_smooth a)
  let Re : Realis S (mCoordIdeal y') :=
    { arith := har', J := J, R := R, π := id, holo := holoMap_id R.A, deg := 1, deg_pos := one_pos, br := ∅,
      degree := isDegreeOff_id R.A, ref := Sum.elim r₁ r₂, line := Sum.elim n₁ n₂,
      ref_smooth := by
        rintro (a | a)
        exacts [sm₁ a, sm₂ a]
      ref_pot := by
        rintro (a | a) x hx
        · obtain ⟨V, hV, hxV, G, hG, h⟩ := p₁ a _ (hr₁ a) x hx
          exact ⟨V, hV, hxV, G, hG, h⟩
        · obtain ⟨V, hV, hxV, G, hG, h⟩ := p₂ a _ (hr₂ a) x hx
          exact ⟨V, hV, hxV, G, hG, h⟩
      line_deg := by
        rintro (a | a) t
        · show (n₁ a t).a = (r₁ a).a
          rw [(hn₁ a t).1, (hr₁ a).1, Re₁.line_deg]
        · show (n₂ a t).a = (r₂ a).a
          rw [(hn₂ a t).1, (hr₂ a).1, Re₂.line_deg]
      line_smooth := by
        rintro (a | a) t ht ht'
        · exact hp₁.2.1 _ _ (hn₁ a t) (Re₁.line_smooth a t ht (ht'.trans ht₁))
        · exact hp₂.2.1 _ _ (hn₂ a t) (Re₂.line_smooth a t ht (ht'.trans ht₂))
      line_eq := by
        rintro (a | a) t ht ht' x
        · show Real.log ((n₁ a t).h (R.lift x x)) = Real.log ((r₁ a).h (R.lift x x)) + S₁.phT a t (π₁ x)
          rw [(hn₁ a t).2, (hr₁ a).2]
          exact q₁ a t ht (ht'.trans ht₁) x
        · show Real.log ((n₂ a t).h (R.lift x x)) = Real.log ((r₂ a).h (R.lift x x)) + S₂.phT a t (π₂ x)
          rw [(hn₂ a t).2, (hr₂ a).2]
          exact q₂ a t ht (ht'.trans ht₂) x }
  simp only [SameSing] at hS
  choose f₀ g₀ hfg using hS
  have hiso : ∀ a, IsLineIso (mCoordIdeal y') (r₁ a).a (r₂ a).a (rename v (f₀ a)) (rename v (g₀ a)) := by
    intro a
    rw [(hr₁ a).1, (hr₂ a).1, (hjb.2.2 K₁ ι₁ K ι K' ι' κ₁ v₁ κ v hb₁ hb).2,
      (hjb.2.2 K₂ ι₂ K ι K' ι' κ₂ v₂ κ v hb₂ hb).2]
    exact (GlobalTheory.T.line_isomorphism_groupoid_laws K ι _ har.2.1).2.2.2.2 K' ι' κ v _ hb e₀ _ _ _ _ (hfg a).1
  choose w hw hinv hsm using fun a => GlobalTheory.T.line_isomorphism_defect_function K' ι' _ J D R (r₁ a) (r₂ a) (rename v (f₀ a))
    (rename v (g₀ a)) har'.2.1 (hiso a) (sm₁ a) (sm₂ a)
  have hmain : ∀ a x, x ∉ bdry s → S₁.ph a (π₁ x) = S₂.ph a (π₂ x) + w a (R.lift x x) := by
    intro a x hx
    have hzP : R.lift x x ∈ mcPts (mCoordIdeal y') := R.mem x x (R.mem_U x)
    have hz : (fun p => R.lift x x (v p)) ∈ mcPts (mCoordIdeal y) :=
      e₀ ▸ (GlobalTheory.T.block_pullback_herm_line K ι K' ι' κ v hb).2.2.1 _ _ hzP
    have hne : evC (R.lift x x) (rename v B) ≠ 0 := fun h => hx ((hbd x).2 h)
    have hβ' : evC (fun p => R.lift x x (v p)) β ≠ 0 := fun h => hne (by rw [hB0, h]; simp)
    have hx₁ : π₁ x ∉ bdry S₁.s := fun h => hne (hbd₁ x h)
    have hx₂ : π₂ x ∉ bdry S₂.s := fun h => hne (hbd₂ x h)
    have hm1 : (fun p => R.lift x x ((v ∘ v₁) p)) ∈ mcPts (mCoordIdeal (y ∘ v₁)) :=
      e₁ ▸ hp₁.2.2.1 _ _ hzP
    have hm2 : (fun p => R.lift x x ((v ∘ v₂) p)) ∈ mcPts (mCoordIdeal (y ∘ v₂)) :=
      e₂ ▸ hp₂.2.2.1 _ _ hzP
    obtain ⟨y₁, hy₁⟩ := GlobalTheory.T.log_resolution_covers_complex_points K₁ ι₁ _ _ D Re₁.R Re₁.arith _ hm1
    obtain ⟨y₂, hy₂⟩ := GlobalTheory.T.log_resolution_covers_complex_points K₂ ι₂ _ _ D Re₂.R Re₂.arith _ hm2
    have ε₁ : π₁ x = Re₁.π y₁ := l₁ x y₁ hy₁
    have ε₂ : π₂ x = Re₂.π y₂ := l₂ x y₂ hy₂
    obtain ⟨u, t, hut, hu⟩ := exists_pair (hfg a).1.2 hz
    have key := (hfg a).2 _ hz hβ' y₁ y₂ hy₁ hy₂ (ε₁ ▸ hx₁) (ε₂ ▸ hx₂) u t hut hu
    have hmem : rename v u * rename v (f₀ a) - rename v t * rename v (g₀ a) ∈ mCoordIdeal y' := by
      have : rename v (u * f₀ a - t * g₀ a) ∈ mCoordIdeal y' := by
        have h' : u * f₀ a - t * g₀ a ∈ imageZ v (mCoordIdeal y') := e₀ ▸ hut
        exact h'
      simpa using this
    have hdf := hw a _ hzP (rename v u) (rename v t) hmem (by rw [evC_rename]; exact hu)
    rw [evC_rename, evC_rename, (hr₂ a).2, (hr₁ a).2] at hdf
    have h3 : w a (R.lift x x) = S₁.ph a (π₁ x) - S₂.ph a (π₂ x) := by
      rw [ε₁, ε₂]
      exact hdf.trans key
    linarith
  refine ⟨S, Re, fun a => rename v (f₀ a), fun a => rename v (g₀ a), fun a x => w a (R.lift x x), rfl, ht₁, ht₂,
    fun a t => ⟨hn₁ a t, hn₂ a t⟩, hiso, hsm, fun a x hx => hmain a x hx, ?_⟩
  exact fun a x u t h1 h2 => hw a _ (R.mem x x (R.mem_U x)) u t h1 h2
end GlobalTheory.CompanionTheory.Ar.Cmp.BuildK
