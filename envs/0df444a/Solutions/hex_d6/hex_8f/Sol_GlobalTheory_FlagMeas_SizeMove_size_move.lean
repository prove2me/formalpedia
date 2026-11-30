-- Prove2me | solution 1 for GlobalTheory.FlagMeas.SizeMove.size_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:22:47.064678+00:00
-- url     : https://prove2.me/submissions/4d981915-3d74-4c27-a437-318f0fe444a5

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_41.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsSatFlagOne
import Definitions.hex_d3.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalCanonicalFiltrationStepsAutPoint
import Definitions.hex_cf.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointMajorantFramesGiveMajorants
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GradedPieceSizesUnipotentLeviCompactMove
import Theorems.hex_a2.hex_59.Thm_GlobalTheory_FlagMeas_SizeMove_detOn_nonneg
import Theorems.hex_56.hex_c6.Thm_GlobalTheory_FlagMeas_SizeMove_detOn_mul
import Theorems.hex_ed.hex_2c.Thm_GlobalTheory_FlagMeas_SizeMove_detOn_unipotent
import Theorems.hex_4b.hex_88.Thm_GlobalTheory_FlagMeas_SizeMove_flagN_nil
import Theorems.hex_91.hex_3d.Thm_GlobalTheory_FlagMeas_SizeMove_ht_move
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c3.hex_98.Thm_Formalism_HN_plLat
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_34.hex_b0.Thm_GlobalTheory_Count_FrameMajorant_frames_give_majorants
import Theorems.hex_69.hex_36.Thm_GlobalTheory_Count_FrameMajorant_frm_unit
import Theorems.hex_85.hex_f8.Thm_GlobalTheory_Count_PerpStep_htQ_eq
import Theorems.hex_6b.hex_9e.Thm_GlobalTheory_Count_PerpStep_ht_eq
import Theorems.hex_bf.hex_fb.Thm_GlobalTheory_Count_PerpStep_sat_inf
import Theorems.hex_7e.hex_e7.Thm_GlobalTheory_PointLattice_lamX_selfDual
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
namespace GlobalTheory.FlagMeas.SizeMove
section LinAlg
variable {n : ℕ}
end LinAlg
variable (I : AutInst)
private theorem detOn_pos_of_isUnit_det_of_mapsTo {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ) (hg : IsUnit g.det)
    (W : Submodule ℂ (Fin n → ℂ)) (hW : ∀ y ∈ W, g *ᵥ y ∈ W) : 0 < detOn g W := by
  have hW' : ∀ y ∈ W, Matrix.toLin' g y ∈ W := fun y hy => by rw [Matrix.toLin'_apply]; exact hW y hy
  unfold detOn
  rw [dif_pos hW']
  apply norm_pos_iff.2
  apply IsUnit.ne_zero
  apply (LinearMap.isUnit_iff_isUnit_det _).1
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  apply Subtype.ext
  have h1 : g *ᵥ (y : Fin n → ℂ) = 0 := by
    simpa [Matrix.toLin'_apply] using congrArg Subtype.val hy
  have h3 : (y : Fin n → ℂ) = g⁻¹ *ᵥ (g *ᵥ (y : Fin n → ℂ)) := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hg, Matrix.one_mulVec]
  rw [h3, h1, Matrix.mulVec_zero]
  rfl
private theorem rpow_mul_sq_rpow_inv_pow_eq (f j : ℕ) (hf : (f : ℝ) ≠ 0) (hj : (j : ℝ) ≠ 0) (h0 q : ℝ) (hh : 0 ≤ h0)
    (hq : 0 ≤ q) :
    ((h0 * q ^ 2) ^ ((1 : ℝ) / (2 * (f : ℝ) * (j : ℝ)))) ^ f =
      (h0 ^ ((1 : ℝ) / (2 * (f : ℝ) * (j : ℝ)))) ^ f * q ^ ((1 : ℝ) / j) := by
  rw [Real.mul_rpow hh (by positivity), mul_pow]
  congr 1
  rw [← Real.rpow_natCast ((q ^ 2) ^ ((1 : ℝ) / (2 * (f : ℝ) * (j : ℝ)))), ← Real.rpow_mul (by positivity),
    ← Real.rpow_natCast q 2, ← Real.rpow_mul hq]
  congr 1
  push_cast
  field_simp
end GlobalTheory.FlagMeas.SizeMove
end
end

set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.FlagMeas GlobalTheory.FlagMeas.SizeMove
variable (I : AutInst)
namespace GlobalTheory.FlagMeas.SizeMove
theorem _root_.solution : ∀ (I : AutInst) (xf : I.Gf) (a : ℕ) (j : Fin a → ℕ), (∀ i, 1 ≤ j i) → ∀ (S : Fin (a + 1) → Submodule (𝓞 I.E) (Fin I.n → I.E)), IsSatFlag I (lamX I (1, xf)) j S → ∀ u m k : I.Ginf, (∀ v, u v ∈ flagN (I.ε v) (flagAt I S v)) → (∀ v, m v ∈ flagM (I.ε v) (flagAt I S v)) → (∀ v, k v ∈ maxK (I.ε v)) → ∀ i : Fin a, Formalism.HN.sizeQ (bas I) (frm I (u * m * k, xf)) (S i.succ) (S i.castSucc) ^ I.f = Formalism.HN.sizeQ (bas I) (frm I (1, xf)) (S i.succ) (S i.castSucc) ^ I.f * ∏ v, locSize j (flagAt I S v) (uMat (m v)) i := by
  intro I xf a j hj S hsat u m k hu hm hk i
  unfold IsSatFlag at hsat
  obtain ⟨h0, hmono, hrk, hmem, -⟩ := hsat
  have hfgΛ : (lamX I (1, xf)).FG := (GlobalTheory.PointLattice.lamX_selfDual I (1, xf)).2.1
  have hfg : ∀ l, (S l).FG := fun l => Submodule.FG.of_le hfgΛ fun y hy => ((hmem l y).1 hy).1
  have hX : ∀ x : I.GA, ∀ w, IsUnit (frm I x w).det := fun x w => GlobalTheory.Count.FrameMajorant.frm_unit I x w
  have hFM := GlobalTheory.Count.FrameMajorant.frames_give_majorants I (1, xf)
  have hTC : IsTotallyComplex I.E := hFM.1
  have hnPl : Formalism.HN.nPl I.E = I.f := hFM.2.1
  have hsatQ : ∀ x : I.GA, Formalism.HN.IsSat (Formalism.HermitianLatticesTheory.realize (bas I) (frm I x)) (S i.succ) (S i.castSucc) := by
    intro x
    have h := GlobalTheory.Count.PerpStep.sat_inf (bas I) (frm I x) (hX x) (S i.succ) (hfg _)
      (Submodule.span I.E (S i.castSucc : Set (Fin I.n → I.E)))
    convert h using 1
    ext y
    simp only [Submodule.mem_inf, Submodule.restrictScalars_mem]
    constructor
    · intro hy
      exact ⟨hmono (Fin.castSucc_lt_succ (i := i)).le hy, Submodule.subset_span hy⟩
    · rintro ⟨h1, h2⟩
      exact (hmem _ y).2 ⟨((hmem _ y).1 h1).1, h2⟩
  have hhtpos : ∀ x : I.GA, ∀ l, 0 < Formalism.HN.ht (bas I) (frm I x) (S l) := fun x l =>
    (Formalism.HN.plLat I.E (Fin I.n → I.E) (Fin I.n) (bas I) (frm I x) (hX x) (S l) (hfg l)).2.2
  have hhtQ : ∀ x : I.GA, Formalism.HN.htQ (bas I) (frm I x) (S i.succ) (S i.castSucc) =
      Formalism.HN.ht (bas I) (frm I x) (S i.succ) / Formalism.HN.ht (bas I) (frm I x) (S i.castSucc) := by
    intro x
    rw [GlobalTheory.Count.PerpStep.htQ_eq (bas I) (frm I x) (hX x) _ _ (hfg _) (hsatQ x),
      GlobalTheory.Count.PerpStep.ht_eq (bas I) (frm I x) (hX x) _ (hfg _),
      GlobalTheory.Count.PerpStep.ht_eq (bas I) (frm I x) (hX x) _ (hfg _), ← Real.exp_sub]
    congr 1
    ring
  have hflag0 : ∀ v, flagAt I S v 0 = ⊥ := by
    intro v
    simp [flagAt, h0]
    exact Matrix.mulVec_zero _
  have hmonoF : ∀ v, Monotone (flagAt I S v) := fun v l l' hll' =>
    Submodule.span_mono (Set.image_mono (hmono hll'))
  have hWm : ∀ v l, ∀ y ∈ flagAt I S v l, uMat (m v) *ᵥ y ∈ flagAt I S v l :=
    fun v l y hy => (hm v l y hy).1
  have hWu : ∀ v l, ∀ y ∈ flagAt I S v l, uMat (u v) *ᵥ y ∈ flagAt I S v l :=
    fun v l => (flagN_nil (hflag0 v) (hmonoF v) (hu v) l).1
  have hdu : ∀ v l, detOn (uMat (u v)) (flagAt I S v l) = 1 := fun v l =>
    detOn_unipotent _ _ (hWu v l) l (flagN_nil (hflag0 v) (hmonoF v) (hu v) l).2
  have hdet : ∀ v l, detOn (uMat ((u * m) v)) (flagAt I S v l) = detOn (uMat (m v)) (flagAt I S v l) := by
    intro v l
    rw [show uMat ((u * m) v) = uMat (u v) * uMat (m v) from rfl,
      detOn_mul _ _ _ (hWu v l) (hWm v l), hdu, one_mul]
  have hWum : ∀ v l, ∀ y ∈ flagAt I S v l, uMat ((u * m) v) *ᵥ y ∈ flagAt I S v l := by
    intro v l y hy
    rw [show uMat ((u * m) v) = uMat (u v) * uMat (m v) from rfl, ← Matrix.mulVec_mulVec]
    exact hWu v l _ (hWm v l y hy)
  have hmove : ∀ l, Formalism.HN.ht (bas I) (frm I (u * m * k, xf)) (S l) *
      (∏ v, detOn (uMat (m v)) (flagAt I S v l)) ^ 2 = Formalism.HN.ht (bas I) (frm I (1, xf)) (S l) := by
    intro l
    have h := ht_move I S l (hfg l) xf (u * m) k (fun v => hWum v l) hk
    simpa only [hdet] using h
  have hDpos : ∀ l, 0 < ∏ v, detOn (uMat (m v)) (flagAt I S v l) := fun l =>
    Finset.prod_pos fun v _ => detOn_pos_of_isUnit_det_of_mapsTo _ ((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit _)) _ (hWm v l)
  have hls : ∏ v, locSize j (flagAt I S v) (uMat (m v)) i =
      ((∏ v, detOn (uMat (m v)) (flagAt I S v i.castSucc)) /
        ∏ v, detOn (uMat (m v)) (flagAt I S v i.succ)) ^ ((1 : ℝ) / j i) := by
    unfold locSize
    rw [Real.finsetProd_rpow _ _ (fun v _ => div_nonneg (detOn_nonneg _ _) (detOn_nonneg _ _)),
      Finset.prod_div_distrib, neg_div, Real.rpow_neg (div_nonneg (hDpos _).le (hDpos _).le),
      ← Real.inv_rpow (div_nonneg (hDpos _).le (hDpos _).le), inv_div]
  have hjr : ((Formalism.HN.rkK (S i.succ) : ℝ) - Formalism.HN.rkK (S i.castSucc)) = (j i : ℝ) := by
    rw [hrk i]; push_cast; ring
  have hsz : ∀ x : I.GA, Formalism.HN.sizeQ (bas I) (frm I x) (S i.succ) (S i.castSucc) =
      Formalism.HN.htQ (bas I) (frm I x) (S i.succ) (S i.castSucc) ^ ((1 : ℝ) / (2 * (I.f : ℝ) * (j i : ℝ))) := by
    intro x
    unfold Formalism.HN.sizeQ
    rw [hnPl, hjr]
  have hQ1 : Formalism.HN.htQ (bas I) (frm I (u * m * k, xf)) (S i.succ) (S i.castSucc) =
      Formalism.HN.htQ (bas I) (frm I (1, xf)) (S i.succ) (S i.castSucc) *
        ((∏ v, detOn (uMat (m v)) (flagAt I S v i.castSucc)) /
          ∏ v, detOn (uMat (m v)) (flagAt I S v i.succ)) ^ 2 := by
    rw [hhtQ, hhtQ, ← hmove i.succ, ← hmove i.castSucc]
    have h1 := hhtpos (u * m * k, xf) i.succ
    have h2 := hhtpos (u * m * k, xf) i.castSucc
    have h3 := hDpos i.succ
    have h4 := hDpos i.castSucc
    field_simp
  have hf0 : (I.f : ℝ) ≠ 0 := by
    rw [← hnPl]; unfold Formalism.HN.nPl; exact Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hj0 : (j i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := hj i; omega)
  rw [hsz, hsz, hQ1, hls]
  apply rpow_mul_sq_rpow_inv_pow_eq _ _ hf0 hj0
  · rw [hhtQ]; exact div_nonneg (hhtpos _ _).le (hhtpos _ _).le
  · exact div_nonneg (hDpos _).le (hDpos _).le
end GlobalTheory.FlagMeas.SizeMove
