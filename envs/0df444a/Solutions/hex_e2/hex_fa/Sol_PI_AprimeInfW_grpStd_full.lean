-- Prove2me | solution 1 for PI.AprimeInfW.grpStd_full
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:00:37.264357+00:00
-- url     : https://prove2.me/submissions/14b6c820-47ab-4588-89fb-59ba7ec0099b

import Mathlib
import Definitions.hex_57.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_BlockEmb
import Definitions.hex_78.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GrpHaarW
import Definitions.hex_8d.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GaugeVolU
import Definitions.hex_5e.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PlaceV
import Definitions.hex_1e.hex_ba.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GrpTop
import Definitions.hex_79.hex_30.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_BlockGrp
import Theorems.hex_64.hex_2f.Thm_MassDataMassesW_continuous_toInf
import Theorems.hex_31.hex_14.Thm_P2M_PI_AprimeInfW_exp_neg_mul_exp__8d02173b66db
import Theorems.hex_24.hex_d3.Thm_PI_AprimeInfG_embed_conjTranspose
import Theorems.hex_7f.hex_b2.Thm_PI_AprimeInfG_embed_restrict
import Theorems.hex_d7.hex_b5.Thm_PI_AprimeInfG_exp_embed
import Theorems.hex_7e.hex_b2.Thm_PI_AprimeInfG_restrict_embed
import Theorems.hex_5f.hex_43.Thm_PI_AprimeInfG_sum_norm_sq_embed
import Theorems.hex_46.hex_9a.Thm_PI_AprimeInfW_blockEx_holds
import Theorems.hex_1e.hex_20.Thm_PI_AprimeInfW_continuous_embHom
import Theorems.hex_a6.hex_d8.Thm_PI_AprimeInfW_continuous_expU
import Theorems.hex_ff.hex_f5.Thm_PI_AprimeInfW_continuous_kap0_of_lieCompl
import Theorems.hex_11.hex_5f.Thm_PI_AprimeInfW_embHom_injective
import Theorems.hex_8b.hex_50.Thm_PI_AprimeInfW_embHom_surjective
import Theorems.hex_ff.hex_aa.Thm_PI_AprimeInfW_embHom_val
import Theorems.hex_40.hex_a9.Thm_PI_AprimeInfW_expU_val
import Theorems.hex_57.hex_29.Thm_PI_AprimeInfW_expU_zero
import Theorems.hex_3e.hex_34.Thm_PI_AprimeInfW_exp_blk_mul_proj
import Theorems.hex_e5.hex_4e.Thm_PI_AprimeInfW_exp_block_col
import Theorems.hex_7d.hex_c3.Thm_PI_AprimeInfW_exp_mul_injOn
import Theorems.hex_e9.hex_38.Thm_PI_AprimeInfW_exp_neg_mul_exp
import Theorems.hex_65.hex_a9.Thm_PI_AprimeInfW_frob_ur
import Theorems.hex_ab.hex_83.Thm_PI_AprimeInfW_ginfDens_of
import Theorems.hex_9b.hex_19.Thm_PI_AprimeInfW_grpDens_of
import Theorems.hex_72.hex_58.Thm_PI_AprimeInfW_grpHaarH_of
import Theorems.hex_46.hex_21.Thm_PI_AprimeInfW_grpInj_holds
import Theorems.hex_f8.hex_43.Thm_PI_AprimeInfW_grpStd_of
import Theorems.hex_1c.hex_ad.Thm_PI_AprimeInfW_jm_true
import Theorems.hex_e5.hex_48.Thm_PI_AprimeInfW_lie_entry
import Theorems.hex_50.hex_8d.Thm_PI_AprimeInfW_lie_zero_of_cols
import Theorems.hex_ae.hex_7a.Thm_PI_AprimeInfW_orth_CB
import Theorems.hex_9e.hex_d5.Thm_PI_AprimeInfW_placeCharts_of
import Theorems.hex_98.hex_30.Thm_PI_AprimeInfW_rl_ur
import Theorems.hex_ec.hex_c3.Thm_PI_AprimeInfW_sup_eq_gLie
import Theorems.hex_7a.hex_a2.Thm_PI_AprimeInfW_unimodInf_holds
import Theorems.hex_d3.hex_20.Thm_PI_AprimeInfW_ur_rl
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace PI.AprimeInfW
open MeasureTheory Topology Filter Metric Set PI.AprimeInfG
open scoped Matrix
variable {n k : ℕ} {S : Finset (Fin n)}
end PI.AprimeInfW
end
end
section
noncomputable section
namespace PI.AprimeInfW
open MeasureTheory Topology Filter Metric Set PI.AprimeInfG
open scoped Matrix
variable {n k : ℕ} {S : Finset (Fin n)}
end PI.AprimeInfW
end
end
section
noncomputable section
namespace PI.AprimeInfW
open MeasureTheory Topology Filter Metric Set PI.AprimeInfG
open scoped Matrix
variable {n k : ℕ} {S : Finset (Fin n)}
theorem blockHaarV_of (hU : UkChart) (hG : GaugeVolUD) : BlockHaarV := by
  intro n ε S k hk hε _
  let e : Fin k ≃ S := (finCongr hk.symm).trans S.equivFin.symm
  obtain ⟨α, hα, L0, P0, r, D, f1, f2, f3, f4, hr, hDc, hD0, hDm, hDn, hinj, hdens⟩ := hU k (hG k).1
  have hJk := jm_true k

  let L₁ : EuclideanSpace ℝ α →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ := (blockEmbeddingLinearMap e).comp L0
  let P₁ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] EuclideanSpace ℝ α := P0.comp (resBLin e)
  have hL₁ : ∀ y, L₁ y = emb0 e (L0 y) := fun y => rfl
  have hblk : ∀ y, InBlock ε S (L₁ y) := by
    intro y
    refine ⟨?_, fun i j hij => ?_⟩
    · rw [hL₁, ← embed_conjTranspose, embed_mul_jm ε hε, jm_mul_embed ε hε]
      have h := f3 y
      rw [hJk, Matrix.mul_one, Matrix.one_mul] at h
      have := congrArg (emb0 e) h
      rw [show emb0 e (0 : Matrix (Fin k) (Fin k) ℂ) = 0 from (blockEmbeddingAddHom e).map_zero] at this
      rw [← this]
      exact ((blockEmbeddingAddHom e).map_add _ _).symm
    · rw [hL₁]
      rcases hij with hi | hj
      · simp [emb0, hi]
      · simp [emb0, hj]
  have hmem : ∀ y, expU ε (L₁ y) ∈ UstdSub ε S := by
    intro y i hi j
    show ((expU ε (L₁ y) : Formalism.REAL.UJ ε) : (Matrix (Fin n) (Fin n) ℂ)ˣ) j i = _
    rw [expU_val _ _ (hblk y).1]
    exact exp_block_col S _ (hblk y).2 i hi j

  have hchart : ∀ y, embHom ε hε e (expU (fun _ : Fin k => true) (L0 y)) = ⟨expU ε (L₁ y), hmem y⟩ := by
    intro y
    apply Subtype.ext; apply Subtype.ext; apply Units.ext
    rw [embHom_val]
    show blkM e (((expU (fun _ : Fin k => true) (L0 y) : Formalism.REAL.UJ _) : (Matrix (Fin k) (Fin k) ℂ)ˣ) :
      Matrix (Fin k) (Fin k) ℂ) = ((expU ε (L₁ y) : Formalism.REAL.UJ ε) : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    rw [expU_val _ _ (f3 y), expU_val _ _ (hblk y).1, hL₁, exp_embed]
    rfl

  have hgpos : 0 < Formalism.MainNotions.S.Gauge.gaugeU (fun _ : Fin k => true) := (hG k).1.2
  have hvol := (hG k).2
  unfold Formalism.MainNotions.S.Gauge.muGauge at hvol
  rw [Measure.smul_apply, smul_eq_mul] at hvol
  have hfin : Formalism.REAL.muG (fun _ : Fin k => true) Set.univ ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top (by simp [hgpos])] at hvol
    exact ENNReal.ofReal_ne_top hvol.symm
  have hpos : Formalism.REAL.muG (fun _ : Fin k => true) Set.univ ≠ 0 :=
    (Measure.measure_univ_pos.2 (NeZero.ne _)).ne'
  have : IsFiniteMeasure (Formalism.REAL.muG (fun _ : Fin k => true)) := ⟨lt_top_iff_ne_top.2 hfin⟩
  have hcE := continuous_embHom ε hε e
  let ν := (Formalism.REAL.muG (fun _ : Fin k => true)).map (embHom ε hε e)
  have hνu : ν Set.univ = Formalism.REAL.muG (fun _ : Fin k => true) Set.univ := by
    rw [Measure.map_apply hcE.measurable MeasurableSet.univ, Set.preimage_univ]
  refine ⟨α, hα, L₁, P₁, ν, r, D, hmem, fun z => ?_, fun M hM => ?_, hblk, fun z => ?_,
    isMulLeftInvariant_map (embHom ε hε e).toMulHom hcE.measurable (embHom_surjective ε hε e), inferInstance,
    ?_, hr, hDm, hDn, hDc, ?_, ?_, ?_, ?_, fun A hA hAm => ?_⟩
  · show P0 (resB e (emb0 e (L0 z))) = z
    rw [restrict_embed, f1]
  · show emb0 e (L0 (P0 (resB e M))) = M
    have hl : (resB e M)ᴴ * Formalism.REAL.Jm (fun _ : Fin k => true) + Formalism.REAL.Jm (fun _ : Fin k => true) * resB e M = 0 := by
      rw [hJk, Matrix.mul_one, Matrix.one_mul]
      funext a b
      have h := congrFun (congrFun hM.1 (e a)) (e b)
      rw [PI.AprimeInfW.lie_entry] at h
      have ha : ((e a : S) : Fin n) ∈ S := (e a).2
      have hb : ((e b : S) : Fin n) ∈ S := (e b).2
      simp only [hε _ ha, hε _ hb, if_true, mul_one, one_mul] at h
      simpa [resB, Matrix.conjTranspose_apply] using h
    rw [f2 _ hl, embed_restrict e M hM.2]
  · rw [hL₁]
    unfold frob
    rw [sum_norm_sq_embed]
    exact f4 z
  · rw [hνu]; exact hpos
  · rw [hD0]; exact hgpos
  · rw [hνu, hD0]
    have := congrArg ENNReal.toReal hvol
    have hv0 : 0 ≤ Formalism.MainNotions.S.UnitaryVolumeMass.volU k := by
      unfold Formalism.MainNotions.S.UnitaryVolumeMass.volU; exact Finset.prod_nonneg fun i _ => by positivity
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2 hgpos.le), ENNReal.toReal_ofReal hv0] at this
    rw [← this]
    field_simp
  · exact (continuous_expU ε (fun y => L₁ y) L₁.continuous_of_finiteDimensional fun y => (hblk y).1).subtype_mk _
  · intro y hy y' hy' he'
    apply hinj hy hy'
    apply embHom_injective ε hε e
    rw [hchart, hchart]
    exact he'
  · have himg : (fun y => (⟨expU ε (L₁ y), hmem y⟩ : UstdSub ε S)) '' A =
        embHom ε hε e '' ((fun z => expU (fun _ : Fin k => true) (L0 z)) '' A) := by
      rw [Set.image_image]
      exact Set.image_congr fun y _ => (hchart y).symm
    have hcont : Continuous (fun y => (⟨expU ε (L₁ y), hmem y⟩ : UstdSub ε S)) :=
      (continuous_expU ε (fun y => L₁ y) L₁.continuous_of_finiteDimensional fun y => (hblk y).1).subtype_mk _
    have hinj' : Set.InjOn (fun y => (⟨expU ε (L₁ y), hmem y⟩ : UstdSub ε S)) A := by
      intro y hy y' hy' he'
      apply hinj (hA hy) (hA hy')
      apply embHom_injective ε hε e
      rw [hchart, hchart]
      exact he'
    have hmeas : MeasurableSet ((fun y => (⟨expU ε (L₁ y), hmem y⟩ : UstdSub ε S)) '' A) :=
      hAm.image_of_continuousOn_injOn hcont.continuousOn hinj'
    rw [Measure.map_apply hcE.measurable hmeas, himg, (embHom_injective ε hε e).preimage_image]
    exact hdens A hA hAm
end PI.AprimeInfW
end
end
section
noncomputable section
namespace PI.AprimeInfW
open MeasureTheory Topology Filter Metric Matrix Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct
theorem chiStab' : ChiStab := by
  intro D X u' hb c S ι η _ _ L L₁ ctx y
  unfold chiOf
  refine (ctx.2.1.2 _).2 fun v i hi j => ?_
  show (((expU (X.B.I.ε v) (L₁ y v) : Formalism.REAL.UJ (X.B.I.ε v)) :
    (Matrix (Fin X.B.I.n) (Fin X.B.I.n) ℂ)ˣ) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) ℂ) j i = _
  rw [expU_val _ _ (ctx.2.2.2.1 y v).1]
  exact exp_block_col (S v) _ (ctx.2.2.2.1 y v).2 i hi j
end PI.AprimeInfW
end
end
section
noncomputable section
namespace PI.AprimeInfW
open MeasureTheory Topology Filter Metric Set Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
open scoped Matrix
section Chart
variable {n : ℕ}
theorem chart_injOn {α β : Type} [Fintype α] [Fintype β] (ε : Fin n → Bool) (S : Finset (Fin n))
    (L₀ : EuclideanSpace ℝ α →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ) (L₁ : EuclideanSpace ℝ β →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (h3 : ∀ z, InCompl ε S (L₀ z)) (h4 : ∀ z, frob (L₀ z) = ‖z‖ ^ 2)
    (h7 : ∀ z, InBlock ε S (L₁ z)) (h8 : ∀ z, frob (L₁ z) = ‖z‖ ^ 2) :
    ∃ r : ℝ, 0 < r ∧ Set.InjOn (fun z : EuclideanSpace ℝ α × EuclideanSpace ℝ β =>
      expU ε (L₀ z.1) * expU ε (L₁ z.2)) (ball 0 r) := by
  set P := Matrix.diagonal (fun k => if k ∈ S then (0 : ℂ) else 1) with hP
  have hz : ∀ {γ : Type} [Fintype γ] (L' : EuclideanSpace ℝ γ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ),
      (∀ z, frob (L' z) = ‖z‖ ^ 2) → ∀ x, L' x = 0 → x = 0 := by
    intro γ _ L' hn x hx
    have := hn x
    rw [hx] at this
    simp only [frob, Matrix.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero] at this
    exact norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this.symm)
  obtain ⟨r1, hr1, hi1⟩ := exp_mul_injOn (V := Unit) (LinearMap.pi fun _ => L₀) (fun _ => P) fun x hx =>
    hz L₀ h4 x (lie_zero_of_cols ε S _ (h3 x).1 (h3 x).2 (hx ()))
  obtain ⟨r2, hr2, hi2⟩ := exp_mul_injOn (V := Unit) (LinearMap.pi fun _ => L₁) (fun _ => 1) fun x hx =>
    hz L₁ h8 x (by simpa using hx ())
  refine ⟨min r1 r2, lt_min hr1 hr2, fun z hz' z' hz'' he => ?_⟩
  have hb1 : ∀ p : EuclideanSpace ℝ α × EuclideanSpace ℝ β, p ∈ ball 0 (min r1 r2) → p.1 ∈ ball 0 r1 ∧ p.2 ∈ ball 0 r2 := by
    intro p hp
    rw [mem_ball_zero_iff, Prod.norm_def] at hp
    exact ⟨mem_ball_zero_iff.2 ((le_max_left _ _).trans_lt (hp.trans_le (min_le_left _ _))),
      mem_ball_zero_iff.2 ((le_max_right _ _).trans_lt (hp.trans_le (min_le_right _ _)))⟩

  have hm : NormedSpace.exp (L₀ z.1) * NormedSpace.exp (L₁ z.2) =
      NormedSpace.exp (L₀ z'.1) * NormedSpace.exp (L₁ z'.2) := by
    have := congrArg (fun g : Formalism.REAL.UJ ε => ((g : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)) he
    simp only [Subgroup.coe_mul, Units.val_mul] at this
    rwa [expU_val _ _ (h3 z.1).1, expU_val _ _ (h7 z.2).1, expU_val _ _ (h3 z'.1).1,
      expU_val _ _ (h7 z'.2).1] at this
  have hblk : ∀ y, ∀ i j, (i ∉ S ∨ j ∉ S) → (-L₁ y) i j = 0 := fun y i j hij => by
    simp [(h7 y).2 i j hij]
  have hx : z.1 = z'.1 := by
    apply hi1 (hb1 z hz').1 (hb1 z' hz'').1
    funext u
    show NormedSpace.exp (L₀ z.1) * P = NormedSpace.exp (L₀ z'.1) * P
    have e1 : NormedSpace.exp (L₀ z.1) =
        NormedSpace.exp (L₀ z'.1) * NormedSpace.exp (L₁ z'.2) * NormedSpace.exp (-L₁ z.2) := by
      rw [← hm, Matrix.mul_assoc, exp_neg_mul_exp, Matrix.mul_one]
    rw [e1, Matrix.mul_assoc, Matrix.mul_assoc, exp_blk_mul_proj S _ (hblk z.2), exp_blk_mul_proj S _ (h7 z'.2).2]
  have hy : z.2 = z'.2 := by
    apply hi2 (hb1 z hz').2 (hb1 z' hz'').2
    funext u
    show NormedSpace.exp (L₁ z.2) * 1 = NormedSpace.exp (L₁ z'.2) * 1
    rw [hx] at hm
    have := congrArg (fun A => NormedSpace.exp (-L₀ z'.1) * A) hm
    simp only [← Matrix.mul_assoc, exp_neg_mul_exp', Matrix.one_mul] at this
    rw [this]
  exact Prod.ext hx hy
end Chart
end PI.AprimeInfW
end
end
section
noncomputable section
namespace PI.AprimeInfW
open MeasureTheory Topology Filter Metric Set Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
open scoped Matrix
theorem placeChartV_of (hE : ExpProdU) : PlaceChartV := by
  intro n ε S hSε hgd
  set m := (subC ε S).map (rlM n) with hm
  set h := (subB ε S).map (rlM n) with hh
  let bm := stdOrthonormalBasis ℝ m
  let bh := stdOrthonormalBasis ℝ h
  let L0' : EuclideanSpace ℝ (Fin (Module.finrank ℝ m)) ≃ₗᵢ[ℝ] m := bm.repr.symm
  let L1' : EuclideanSpace ℝ (Fin (Module.finrank ℝ h)) ≃ₗᵢ[ℝ] h := bh.repr.symm
  obtain ⟨r, hr, D, hDc, hD0, hDm, hdens⟩ :=
    hE n ε m h (sup_eq_gLie ε S) (orth_CB ε S) _ _ L0' L1' hgd
  let L₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ m)) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    (urM n).comp (m.subtype.comp L0'.toLinearEquiv.toLinearMap)
  let P₀ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ m)) :=
    L0'.symm.toLinearEquiv.toLinearMap.comp ((m.orthogonalProjection : _ →L[ℝ] m).toLinearMap.comp (rlM n))
  let L₁ : EuclideanSpace ℝ (Fin (Module.finrank ℝ h)) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    (urM n).comp (h.subtype.comp L1'.toLinearEquiv.toLinearMap)
  let P₁ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ h)) :=
    L1'.symm.toLinearEquiv.toLinearMap.comp ((h.orthogonalProjection : _ →L[ℝ] h).toLinearMap.comp (rlM n))
  have hL0 : ∀ z, L₀ z = urM n (L0' z : EuclideanSpace ℝ (Fin n × Fin n × Bool)) := fun z => rfl
  have hL1 : ∀ z, L₁ z = urM n (L1' z : EuclideanSpace ℝ (Fin n × Fin n × Bool)) := fun z => rfl
  have h1 : ∀ z, P₀ (L₀ z) = z := by
    intro z
    show L0'.symm (m.orthogonalProjection (rlM n (urM n (L0' z : EuclideanSpace ℝ (Fin n × Fin n × Bool))))) = z
    rw [rl_ur, Submodule.orthogonalProjection_mem_subspace_eq_self, LinearIsometryEquiv.symm_apply_apply]
  have h2 : ∀ M, InCompl ε S M → L₀ (P₀ M) = M := by
    intro M hM
    have hmem : rlM n M ∈ m := Submodule.mem_map_of_mem (p := subC ε S) hM
    show urM n (L0' (L0'.symm (m.orthogonalProjection (rlM n M))) : EuclideanSpace ℝ (Fin n × Fin n × Bool)) = M
    rw [LinearIsometryEquiv.apply_symm_apply,
      Submodule.orthogonalProjection_mem_subspace_eq_self (⟨rlM n M, hmem⟩ : m)]
    exact ur_rl M
  have h3 : ∀ z, InCompl ε S (L₀ z) := by
    intro z
    obtain ⟨X, hX, hXe⟩ := (L0' z).2
    rw [hL0, ← hXe, ur_rl]
    exact hX
  have h4 : ∀ z, frob (L₀ z) = ‖z‖ ^ 2 := by
    intro z
    rw [hL0, frob_ur]
    exact congrArg (· ^ 2) ((Submodule.coe_norm (L0' z)).symm.trans (L0'.norm_map z))
  have h5 : ∀ z, P₁ (L₁ z) = z := by
    intro z
    show L1'.symm (h.orthogonalProjection (rlM n (urM n (L1' z : EuclideanSpace ℝ (Fin n × Fin n × Bool))))) = z
    rw [rl_ur, Submodule.orthogonalProjection_mem_subspace_eq_self, LinearIsometryEquiv.symm_apply_apply]
  have h6 : ∀ M, InBlock ε S M → L₁ (P₁ M) = M := by
    intro M hM
    have hmem : rlM n M ∈ h := Submodule.mem_map_of_mem (p := subB ε S) hM
    show urM n (L1' (L1'.symm (h.orthogonalProjection (rlM n M))) : EuclideanSpace ℝ (Fin n × Fin n × Bool)) = M
    rw [LinearIsometryEquiv.apply_symm_apply,
      Submodule.orthogonalProjection_mem_subspace_eq_self (⟨rlM n M, hmem⟩ : h)]
    exact ur_rl M
  have h7 : ∀ z, InBlock ε S (L₁ z) := by
    intro z
    obtain ⟨X, hX, hXe⟩ := (L1' z).2
    rw [hL1, ← hXe, ur_rl]
    exact hX
  have h8 : ∀ z, frob (L₁ z) = ‖z‖ ^ 2 := by
    intro z
    rw [hL1, frob_ur]
    exact congrArg (· ^ 2) ((Submodule.coe_norm (L1' z)).symm.trans (L1'.norm_map z))
  obtain ⟨rI, hrI, hinj⟩ := chart_injOn ε S L₀ L₁ h3 h4 h7 h8
  have hofr : ∀ z, ENNReal.ofReal (max (D z) 0) = ENNReal.ofReal (D z) := by
    intro z
    rcases le_total (D z) 0 with hz | hz
    · rw [max_eq_right hz, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos hz]
    · rw [max_eq_left hz]
  refine ⟨_, _, inferInstance, inferInstance, L₀, P₀, L₁, P₁, min r rI, fun z => max (D z) 0,
    h1, h2, h3, h4, h5, h6, h7, h8, lt_min hr hrI, hDc.max continuousAt_const, ?_, hDm.max measurable_const,
    fun z => le_max_right _ _, ?_, hinj.mono (ball_subset_ball (min_le_right _ _)), fun A hA hAm => ?_⟩
  · simp only
    rw [hD0]
    exact max_eq_left hgd.2.le
  · exact (continuous_expU ε (fun z : EuclideanSpace ℝ (Fin (Module.finrank ℝ m)) ×
        EuclideanSpace ℝ (Fin (Module.finrank ℝ h)) => L₀ z.1)
      (L₀.continuous_of_finiteDimensional.comp continuous_fst) fun z => (h3 z.1).1).mul
      (continuous_expU ε (fun z : EuclideanSpace ℝ (Fin (Module.finrank ℝ m)) ×
        EuclideanSpace ℝ (Fin (Module.finrank ℝ h)) => L₁ z.2)
      (L₁.continuous_of_finiteDimensional.comp continuous_snd) fun z => (h7 z.2).1)
  · have := hdens A (hA.trans (ball_subset_ball (min_le_left _ _))) hAm
    simp_rw [hofr]
    exact this
end PI.AprimeInfW
end
end
section
noncomputable section
namespace PI.AprimeInfW
theorem grpDens_of_exp (hE : ExpProdU) : GrpDens :=
  grpDens_of (ginfDens_of (placeCharts_of (placeChartV_of hE))) unimodInf_holds
end PI.AprimeInfW
end
end
section
noncomputable section
namespace PI.AprimeInfW
open MeasureTheory Topology Filter Metric Matrix Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct
theorem grpPiecesStd_of (h0 : BlockEx) (hS : ChiStab) (hD : GrpDens) (hH : GrpHaarH) (hI : GrpInj) :
    GrpPiecesStd := by
  intro D X u' ψ hT μinf νinf fibInf hP hb c S ι _ L hc hL
  obtain ⟨η, hη, L₁, hB⟩ := h0 X S
  have ctx : StdCtx X u' hb c S L L₁ := ⟨⟨ψ, hT, μinf, νinf, fibInf, hP⟩, hc, hL, hB⟩
  have hst := hS X u' hb c S L L₁ ctx
  obtain ⟨r1, hr1, d, hdc, hd0, hdens⟩ := hD X u' hb c S L L₁ ctx
  obtain ⟨ν, r2, e, hL', hSF, h0', hf, hr2, hec, he0, hvol, hνd⟩ := hH X u' hb c S L L₁ ctx hst
  obtain ⟨r3, hr3, hinj, hχi⟩ := hI X u' hb c S L L₁ ctx
  have hr : 0 < min r1 (min r2 r3) := lt_min hr1 (lt_min hr2 hr3)
  have h1 : min r1 (min r2 r3) ≤ r1 := min_le_left _ _
  have h2 : min r1 (min r2 r3) ≤ r2 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : min r1 (min r2 r3) ≤ r3 := (min_le_right _ _).trans (min_le_right _ _)
  have hχc : Continuous (fun y => (⟨chiOf X hb c L₁ y, hst y⟩ :
      MulAction.stabilizer (HA (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J) (Y0 X u'))) := by
    apply Continuous.subtype_mk
    have hLc : Continuous L₁ := L₁.continuous_of_finiteDimensional
    exact (MassDataMassesW.continuous_toInf X hb).comp ((continuous_const.mul (continuous_pi fun v =>
      continuous_expU _ (fun y => L₁ y v) ((continuous_apply v).comp hLc) (fun y => (hB.1 y v).1))).mul
        continuous_const)
  have hgpos : 0 < Formalism.MainNotions.S.AutInst.gaugeU X.B.I := Finset.prod_pos fun v _ => (hP.2.2.2.1 v).2
  have hdet1 : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι × EuclideanSpace ℝ η)).det = 1 := by
    simp [ContinuousLinearMap.det]
  refine ⟨η, hη, fun y => ⟨chiOf X hb c L₁ y, hst y⟩, min r1 (min r2 r3),
    fun p => kap0 X hb c L p.1 * chiOf X hb c L₁ p.2, ball 0 (min r1 (min r2 r3)), d, id,
    fun _ => ContinuousLinearMap.id ℝ _, e, ν, hL', hSF, h0', hf, hr,
    (continuous_kap0_of_lieCompl X hb c S L hL).continuousOn, hχc.continuousOn, ?_, ?_, ?_, ?_, Set.injOn_id _, ?_, ?_, ?_,
    continuousAt_id, ?_, hdc, hec, he0, ?_, ?_⟩
  · intro a ha b hb' hab
    exact hχi (ball_subset_ball h3 ha) (ball_subset_ball h3 hb') (congrArg Subtype.val hab)
  · intro a ha b hb' hm
    exact hinj a (ball_subset_ball h3 ha) b (ball_subset_ball h3 hb') hm
  · intro A hA hAm
    exact hdens A (hA.trans (ball_subset_ball h1)) hAm
  · intro p _
    exact hasFDerivWithinAt_id p _
  · rw [Set.image_id]
  · intro p _
    rfl
  · intro s hs hsr
    exact hνd s hs (hsr.trans h2)
  · simp only [hdet1]
    exact continuousAt_const
  · simp only [hdet1, abs_one, one_mul, id]
    rw [hd0]
    exact hgpos
  · simp only [hdet1, abs_one, one_mul, id]
    rw [hd0, gVal, ← hvol]
    ring
end PI.AprimeInfW
end
end
section
noncomputable section
namespace PI.AprimeInfW
theorem grpStd_of_leaves (hE : ExpProdU) (hH : GrpHaarH) : GrpStd :=
  grpStd_of (grpPiecesStd_of blockEx_holds chiStab' (grpDens_of_exp hE) hH grpInj_holds)
end PI.AprimeInfW
end
end
section
noncomputable section
namespace PI.AprimeInfW
theorem grpStd_of_exp_block (hE : ExpProdU) (hBH : BlockHaarV) : GrpStd :=
  grpStd_of_leaves hE (grpHaarH_of hBH)
end PI.AprimeInfW
end
end
section
noncomputable section
namespace PI.AprimeInfW
open MeasureTheory Topology Filter Metric Set PI.AprimeInfG
open scoped Matrix
variable {n k : ℕ} {S : Finset (Fin n)}
theorem ukChart_of (hE : ExpProdU) : UkChart := by
  intro k hgd
  obtain ⟨α, β, hα, hβ, L0, P0, L1, P1, r, D, f1, f2, f3, f4, f5, f6, f7, f8, hr, hDc, hD0, hDm, hDn, hc, hinj,
    hdens⟩ := placeChartV_of hE k (fun _ => true) ∅ (fun i hi => absurd hi (Finset.notMem_empty i)) hgd
  have hL1 : ∀ z, L1 z = 0 := by
    intro z
    funext i j
    exact (f7 z).2 i j (Or.inl (Finset.notMem_empty i))
  have hsub : ∀ z : EuclideanSpace ℝ β, z = 0 := by
    intro z
    rw [← f5 z, hL1, map_zero]
  have hβe : IsEmpty β := ⟨fun b => by
    classical
    have := congrFun (congrArg WithLp.ofLp (hsub (EuclideanSpace.single b 1))) b
    simp at this⟩
  have hvolβ : (volume : Measure (EuclideanSpace ℝ β)) Set.univ = 1 := by
    have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp β).measure_preimage
      (s := Set.univ) MeasurableSet.univ.nullMeasurableSet
    rw [Set.preimage_univ] at hmp
    rw [hmp, MeasureTheory.volume_pi, Measure.pi_univ]
    simp
  refine ⟨α, hα, L0, P0, r, fun y => D (y, 0), f1, fun M hM => f2 M ⟨hM, fun i hi => absurd hi (Finset.notMem_empty i)⟩,
    fun z => (f3 z).1, f4, hr, ?_, hD0, hDm.comp (measurable_id.prodMk measurable_const), fun z => hDn _, ?_, ?_⟩
  · exact ContinuousAt.comp (f := fun y : EuclideanSpace ℝ α => (y, (0 : EuclideanSpace ℝ β))) hDc
      (continuous_id.prodMk continuous_const).continuousAt
  · intro y hy y' hy' he
    have h1 : ((y, (0 : EuclideanSpace ℝ β)) : EuclideanSpace ℝ α × EuclideanSpace ℝ β) ∈ ball 0 r := by
      rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
      exact mem_ball_zero_iff.1 hy
    have h2 : ((y', (0 : EuclideanSpace ℝ β)) : EuclideanSpace ℝ α × EuclideanSpace ℝ β) ∈ ball 0 r := by
      rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
      exact mem_ball_zero_iff.1 hy'
    have := hinj h1 h2 (by simp only [hL1, expU_zero, mul_one]; exact he)
    exact congrArg Prod.fst this
  · intro A hA hAm
    have hAU : A ×ˢ (Set.univ : Set (EuclideanSpace ℝ β)) ⊆ ball 0 r := by
      rintro ⟨x, z⟩ ⟨hx, -⟩
      rw [hsub z, mem_ball_zero_iff, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
      exact mem_ball_zero_iff.1 (hA hx)
    have himg : (fun z : EuclideanSpace ℝ α × EuclideanSpace ℝ β =>
        expU (fun _ : Fin k => true) (L0 z.1) * expU (fun _ : Fin k => true) (L1 z.2)) '' (A ×ˢ Set.univ) =
        (fun z => expU (fun _ : Fin k => true) (L0 z)) '' A := by
      ext g
      constructor
      · rintro ⟨⟨x, z⟩, ⟨hx, -⟩, rfl⟩
        exact ⟨x, hx, by simp [hL1, expU_zero]⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨(x, 0), ⟨hx, Set.mem_univ _⟩, by simp [hL1, expU_zero]⟩
    rw [← himg, hdens _ hAU (hAm.prod MeasurableSet.univ), Measure.volume_eq_prod,
      setLIntegral_prod _ ((hDm.ennreal_ofReal).aemeasurable)]
    refine setLIntegral_congr_fun hAm fun x _ => ?_
    rw [show (fun z : EuclideanSpace ℝ β => ENNReal.ofReal (D (x, z))) = fun _ => ENNReal.ofReal (D (x, 0)) from
      funext fun z => by rw [hsub z], setLIntegral_const, hvolβ, mul_one]
end PI.AprimeInfW
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Topology Filter Metric Set PI.AprimeInfG
open scoped Matrix
variable {n k : ℕ} {S : Finset (Fin n)}
theorem solution (hE : ExpProdU) (hG : GaugeVolUD) : GrpStd := by
  exact grpStd_of_exp_block hE (blockHaarV_of (ukChart_of hE) hG)
