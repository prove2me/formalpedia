-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Lines.lattice_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:12:42.001712+00:00
-- url     : https://prove2.me/submissions/8776a0d7-dfe7-4d32-8ec4-f7760c916327

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_ef.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PLineDegreeBundle
import Definitions.hex_1a.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_BaseChangeIndex
import Definitions.hex_9f.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_GramMat
import Definitions.hex_7b.hex_31.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_IdealNormPrincipalInExtensionStatement
import Definitions.hex_88.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_IdealLineLatticeIndexStatement
import Definitions.hex_1f.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_GramMatrixPosDefConjugateStatement
import Definitions.hex_0d.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LinearIndependentCoordinatesDenominatorStatement
import Definitions.hex_82.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_HermitianLatticeDegreeEqBundleDegreeStatement
import Definitions.hex_71.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SpanBaseChangeCoordinatesStatement
import Definitions.hex_e0.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_ShortVectorOfSubmodule
import Theorems.hex_2b.hex_ca.Thm_GlobalTheory_CompanionTheory_Ar_Lines_ext_span_fg
import Theorems.hex_77.hex_e8.Thm_GlobalTheory_CompanionTheory_Ar_Lines_ext_span_top
import Theorems.hex_2a.hex_0e.Thm_GlobalTheory_T_ideal_line_lattice_index
import Theorems.hex_f7.hex_b7.Thm_GlobalTheory_T_ideal_norm_principal_in_extension
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_20.hex_51.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_LineDegreeBundle_quad_pos_4b2ebda8dd85
import Theorems.hex_93.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_LineDegreeBundle_quad_smul_a3693f548c14
import Theorems.hex_35.hex_83.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_LineDegreeBundle_sum_log_norm_e180af1d2243
import Theorems.hex_3a.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_sum_comp_algebraMap_c5de2bfea3bb
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Lines
noncomputable section
open scoped ComplexOrder nonZeroDivisors
open Matrix
namespace GlobalTheory.CompanionTheory.Ar.Lines
theorem _root_.solution (K : Type) [Field K] [NumberField K] (n : ℕ) (F : HermLattice K n)
    (K' : Type) [Field K'] [NumberField K'] [Algebra K K'] (v : Fin n → K') (hv : v ≠ 0) :
    ∃ (K'' : Type) (_ : Field K'') (_ : NumberField K'') (_ : Algebra K K'') (x : Fin n → K''), x ≠ 0 ∧
      x ∈ Submodule.span (𝓞 K'') ((fun (w : Fin n → K) j => algebraMap K K'' (w j)) '' F.lattice) ∧
      F.lineDegree K' v ≤ -mean K'' (fun τ => Real.log (Real.sqrt
        (star (fun j => τ (x j)) ⬝ᵥ (F.metric (τ.comp (algebraMap K K'')) *ᵥ fun j => τ (x j))).re)) := by
  classical
  set M : Submodule (𝓞 K') (Fin n → K') :=
    Submodule.span (𝓞 K') ((fun (w : Fin n → K) j => algebraMap K K' (w j)) '' F.lattice) with hMdef
  have hfg : M.FG := ext_span_fg F.lattice F.fg
  have htop : Submodule.span K' (M : Set (Fin n → K')) = ⊤ := ext_span_top F.lattice F.span_eq
  obtain ⟨I, d, hI, hd, hIv, hidx⟩ := GlobalTheory.T.ideal_line_lattice_index K' n M hfg htop v hv
  obtain ⟨K'', _, _, _, y, hy0, hyI, hyN⟩ := GlobalTheory.T.ideal_norm_principal_in_extension K' I hI
  letI algK : Algebra K K'' := ((algebraMap K' K'').comp (algebraMap K K')).toAlgebra
  haveI tower : IsScalarTower K K' K'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hdL : (d : K') ≠ 0 := by rwa [Ne, RingOfIntegers.coe_eq_zero_iff]
  have hyL : (y : K'') ≠ 0 := by rwa [Ne, RingOfIntegers.coe_eq_zero_iff]
  set d'' : K'' := algebraMap K' K'' (d : K') with hd''
  have hd''0 : d'' ≠ 0 := (map_ne_zero _).mpr hdL
  set M'' : Submodule (𝓞 K'') (Fin n → K'') :=
    Submodule.span (𝓞 K'') ((fun (w : Fin n → K) j => algebraMap K K'' (w j)) '' F.lattice) with hM''
  have hext : ∀ u ∈ M, (fun j => algebraMap K' K'' (u j)) ∈ M'' := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      exact Submodule.subset_span ⟨w, hw, rfl⟩
    | zero =>
      have : (fun j : Fin n => algebraMap K' K'' ((0 : Fin n → K') j)) = 0 := by funext j; simp
      rw [this]; exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      have : (fun j => algebraMap K' K'' ((x + y) j)) =
          (fun j => algebraMap K' K'' (x j)) + (fun j => algebraMap K' K'' (y j)) := by funext j; simp
      rw [this]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      have : (fun j => algebraMap K' K'' ((a • x) j)) =
          (algebraMap (𝓞 K') (𝓞 K'') a) • (fun j => algebraMap K' K'' (x j)) := by
        funext j
        simp only [Pi.smul_apply, Algebra.smul_def, map_mul]
        rfl
      rw [this]; exact Submodule.smul_mem _ _ hx
  set x : Fin n → K'' := fun j => (y : K'') / d'' * algebraMap K' K'' (v j) with hx
  have hxM : x ∈ M'' := by
    have key : ∀ z ∈ I.map (algebraMap (𝓞 K') (𝓞 K'')),
        (fun j => (z : K'') / d'' * algebraMap K' K'' (v j)) ∈ M'' := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨t, ht, rfl⟩ := hz
        have h1 := hext _ (hIv t ht)
        convert h1 using 2 with j
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_div₀, hd'']
        rfl
      | zero =>
        have : (fun j => ((0 : 𝓞 K'') : K'') / d'' * algebraMap K' K'' (v j)) = 0 := by funext j; simp
        rw [this]; exact Submodule.zero_mem _
      | add a b _ _ ha hb =>
        have : (fun j => ((a + b : 𝓞 K'') : K'') / d'' * algebraMap K' K'' (v j)) =
            (fun j => (a : K'') / d'' * algebraMap K' K'' (v j)) +
              (fun j => (b : K'') / d'' * algebraMap K' K'' (v j)) := by
          funext j
          simp only [Pi.add_apply, map_add, add_div, add_mul]
        rw [this]; exact Submodule.add_mem _ ha hb
      | smul a b _ hb =>
        have : (fun j => ((a • b : 𝓞 K'') : K'') / d'' * algebraMap K' K'' (v j)) =
            a • (fun j => (b : K'') / d'' * algebraMap K' K'' (v j)) := by
          funext j
          have e : ((a • b : 𝓞 K'') : K'') = (a : K'') * (b : K'') := rfl
          rw [e, Pi.smul_apply, Algebra.smul_def]
          change _ = (a : K'') * _
          ring
        rw [this]; exact Submodule.smul_mem _ _ hb
    exact key y hyI
  have hx0 : x ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
    intro h
    have := congrFun h j
    simp only [hx, Pi.zero_apply, mul_eq_zero, div_eq_zero_iff] at this
    rcases this with (h | h) | h
    · exact hyL h
    · exact hd''0 h
    · exact hj ((map_eq_zero _).mp h)
  refine ⟨K'', inferInstance, inferInstance, algK, x, hx0, hxM, ?_⟩
  set Q : (K' →+* ℂ) → ℝ := fun σ => (star (fun j => σ (v j)) ⬝ᵥ
    (F.metric (σ.comp (algebraMap K K')) *ᵥ fun j => σ (v j))).re with hQ
  have hQpos : ∀ σ, 0 < Q σ := fun σ => by
    have hne : (fun j => σ (v j)) ≠ 0 := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
      intro h
      exact hj ((map_eq_zero _).mp (congrFun h j))
    exact (GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.LineDegreeBundle.quad_pos (F.posDef _) hne).2
  set r : ℝ := (Module.finrank K' K'' : ℝ) with hr
  have hrpos : 0 < r := by
    have : 0 < Module.finrank K' K'' := Module.finrank_pos
    rw [hr]; exact_mod_cast this
  have hfr : (Module.finrank ℚ K'' : ℝ) = Module.finrank ℚ K' * r := by
    rw [hr, ← Module.finrank_mul_finrank ℚ K' K'']
    push_cast; ring
  have hfr' : (0 : ℝ) < Module.finrank ℚ K' := by
    have : 0 < Module.finrank ℚ K' := Module.finrank_pos
    exact_mod_cast this
  have hNI : (0 : ℝ) < I.absNorm := by
    have := Ideal.absNorm_eq_zero_iff.not.mpr hI
    exact_mod_cast Nat.pos_of_ne_zero this
  have hNd : (0 : ℝ) < |((Algebra.norm ℚ (d : K') : ℚ) : ℝ)| := by
    rw [abs_pos]
    exact_mod_cast (Algebra.norm_ne_zero_iff.mpr hdL)
  have hterm : ∀ τ : K'' →+* ℂ, Real.log (Real.sqrt
      (star (fun j => τ (x j)) ⬝ᵥ (F.metric (τ.comp (algebraMap K K'')) *ᵥ fun j => τ (x j))).re) =
      Real.log ‖τ (y : K'')‖ - Real.log ‖(τ.comp (algebraMap K' K'')) (d : K')‖ +
        1 / 2 * Real.log (Q (τ.comp (algebraMap K' K''))) := by
    intro τ
    set σ := τ.comp (algebraMap K' K'') with hσ
    have hcomp : τ.comp (algebraMap K K'') = σ.comp (algebraMap K K') := rfl
    have hτx : (fun j => τ (x j)) = (τ (y : K'') / σ (d : K')) • (fun j => σ (v j)) := by
      funext j
      simp only [hx, map_mul, map_div₀, Pi.smul_apply, smul_eq_mul, hd'']
      rfl
    have hc : τ (y : K'') / σ (d : K') ≠ 0 :=
      div_ne_zero ((map_ne_zero _).mpr hyL) ((map_ne_zero _).mpr hdL)
    rw [hcomp, hτx, GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.LineDegreeBundle.quad_smul]
    have hs : star (τ (y : K'') / σ (d : K')) * (τ (y : K'') / σ (d : K')) =
        ((‖τ (y : K'') / σ (d : K')‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']
      push_cast; rfl
    rw [hs, Complex.re_ofReal_mul, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _),
      Real.log_mul (by positivity) (Real.sqrt_pos.mpr (hQpos σ)).ne', Real.log_sqrt (hQpos σ).le,
      norm_div, Real.log_div (norm_ne_zero_iff.mpr ((map_ne_zero _).mpr hyL))
        (norm_ne_zero_iff.mpr ((map_ne_zero _).mpr hdL))]
    ring
  have hsum : ∑ τ : K'' →+* ℂ, Real.log (Real.sqrt
      (star (fun j => τ (x j)) ⬝ᵥ (F.metric (τ.comp (algebraMap K K'')) *ᵥ fun j => τ (x j))).re) =
      r * (Real.log I.absNorm - Real.log |((Algebra.norm ℚ (d : K') : ℚ) : ℝ)| +
        1 / 2 * ∑ σ : K' →+* ℂ, Real.log (Q σ)) := by
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.LineDegreeBundle.sum_log_norm hyL, hyN,
      GroundTheory.Heights₂.Heights.LatticeLemmas.sum_comp_algebraMap K'' (fun σ => Real.log ‖σ (d : K')‖),
      GroundTheory.Heights₂.Heights.LatticeLemmas.sum_comp_algebraMap K'' (fun σ => Real.log (Q σ)),
      GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.LineDegreeBundle.sum_log_norm hdL, Real.log_pow]
    ring
  have hgram : ∀ σ : K' →+* ℂ, Real.log (gramAt (F.metric (σ.comp (algebraMap K K'))) σ (fun _ : Fin 1 => v)).det.re =
      Real.log (Q σ) := by
    intro σ
    rw [Matrix.det_fin_one]
    rfl
  have hline : F.lineDegree K' v =
      (Real.log |((Algebra.norm ℚ (d : K') : ℚ) : ℝ)| - Real.log I.absNorm -
        1 / 2 * ∑ σ : K' →+* ℂ, Real.log (Q σ)) / Module.finrank ℚ K' := by
    rw [HermLattice.lineDegree, normalise, subDegree, hidx, Real.log_div hNd.ne' hNI.ne']
    simp_rw [hgram]
  rw [hline, mean, hsum, hfr]
  apply le_of_eq
  field_simp
  ring
end GlobalTheory.CompanionTheory.Ar.Lines
