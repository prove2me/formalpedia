-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.gauge_kappa_pointwise_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:01:27.916614+00:00
-- url     : https://prove2.me/submissions/548ee1c9-6570-44ae-b34c-a04536988804

import Definitions.hex_da.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_GCore_GenTransferKapCut
import Definitions.hex_9c.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagonalTransferAction
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_28.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedLocSec
import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
import Definitions.hex_49.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGenTransferKPt
import Theorems.hex_5f.hex_dc.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_KPt_frame_const
import Theorems.hex_38.hex_a3.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_KPt_rankOneInnerOperator_apply
import Theorems.hex_aa.hex_de.Thm_Formalism_FourierDecayAlt_P5_Kfp_aeval_act
import Theorems.hex_3e.hex_32.Thm_Formalism_FourierDecayAlt_P5_Kfp_diagonal_transfer_action
import Theorems.hex_07.hex_97.Thm_Formalism_FourierDecayAlt_P5_Kfp_kappa_aeval
import Theorems.hex_bc.hex_23.Thm_Formalism_FourierDecayAlt_P5_Kfp_qdet_symm
import Theorems.hex_fc.hex_9b.Thm_Formalism_FourierDecayAlt_P5_Kfp_sep_real
import Theorems.hex_a6.hex_55.Thm_Formalism_FourierDecayAlt_P_HermitianFormSums_frame_sub
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_fa.hex_e2.Thm_Formalism_FourierDecayAlt_P_NFRadRedA_mem_domR
import Theorems.hex_89.hex_ba.Thm_Formalism_FourierDecayAlt_P_NFRadRedA_muZ_uwb
import Theorems.hex_c7.hex_73.Thm_Formalism_FourierDecayAlt_P_NFRadRedA_uwb_glev
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_a8.hex_27.Thm_Formalism_FourierDecayAlt_P_Qx8_frame_sub
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_1b.hex_82.Thm_Formalism_FourierDecayAlt_Q_LieAlgebraWeightVectors_frame_sub
import Theorems.hex_47.hex_0b.Thm_Formalism_FourierDecayAlt_Q_LieAlgebraWeightVectors_geom_package
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5.Kfp Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KPt
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
theorem _root_.solution : GTKPt := by
  intro Wp Wq _ _ _ _ _ _ P Bs X d hH
  obtain ⟨hPl, hk, hsec, hL, hS, hR, hQ⟩ := hH
  obtain ⟨hP, hz, hz', hTz, hTz', hπ, hπ'⟩ := hPl
  have hT : 0 < Tz P.k P.r Bs.z := by rw [hTz]; exact hP.T_pos
  have hT' : 0 < Tz P.k P.r Bs.z' := by rw [hTz']; exact hP.T'_pos
  have hTT : P.TT = Tz P.k P.r Bs.z * Tz P.k P.r Bs.z' := by rw [hTz, hTz']; rfl

  set ζ₀ : ℂ := ((Real.sqrt (Tz P.k P.r Bs.z * Tz P.k P.r Bs.z') + 1 : ℝ) : ℂ) with hζ₀def
  have hζ₀ : Tz P.k P.r Bs.z * Tz P.k P.r Bs.z' < Complex.normSq ζ₀ := by
    rw [hζ₀def, Complex.normSq_ofReal]
    have h0 : 0 ≤ Tz P.k P.r Bs.z * Tz P.k P.r Bs.z' := (mul_pos hT hT').le
    have hs := Real.sq_sqrt h0
    nlinarith [Real.sqrt_nonneg (Tz P.k P.r Bs.z * Tz P.k P.r Bs.z')]
  set g₀ := NF.muZ P.k P.r Bs.μsec ζ₀
  have hg₀ : g₀ ∈ Glev P.k P.r (Fin.last P.r) :=
    Formalism.FourierDecayAlt.P.NFRadRedA.uwb_glev (Formalism.FourierDecayAlt.P.NFRadRedA.muZ_uwb hsec.1 hζ₀)
  have hGG₀ : GGl P.k P.r Bs.z Bs.z' g₀ ≠ 0 := by
    have := (Formalism.FourierDecayAlt.P.NFRadRedA.mem_domR hz hz' hsec.1 (q := ((fun _ => 1 : Fin P.r → ℂ), ζ₀))
      ⟨fun _ => one_ne_zero, hζ₀⟩).2.2
    exact this.ne'
  obtain ⟨Bs₀, -, -, hB1, -, -, -, -, -, -, -, -⟩ := Formalism.FourierDecayAlt.Q.LieAlgebraWeightVectors.geom_package hz hz' hT hT' hg₀ hGG₀
  have hBz' : IsFrameOf P.k P.r [Bs.z'] Bs₀ := Formalism.FourierDecayAlt.Q.LieAlgebraWeightVectors.frame_sub hB1 (by simp)
  have hπ'r := hπ'.2.1
  have hπ'c := hπ'.2.2.1
  have hu := hπ'.2.2.2.1
  obtain ⟨Y₀, hY₀⟩ := sep_real hP
  set w0 : ℝ := Y₀ + ((P.k : ℝ) - 2) / 2 with hw0
  set C : Module.End ℂ Wq := qdet (Formalism.FourierDecayAlt.Qr.EB Bs.π' Bs₀) (w0 : ℂ) with hCdef
  have hC : C.IsSymmetric := qdet_symm hπ'r hπ'c hu hBz' w0

  set n := Module.finrank ℂ Wq with hn
  set b := hC.eigenvectorBasis hn.symm with hbdef
  set lam : Fin n → ℝ := hC.eigenvalues hn.symm with hlamdef
  have hCb : ∀ i, C (b i) = (lam i : ℂ) • b i := fun i => hC.apply_eigenvectorBasis hn.symm i

  classical
  let ρ₀ : M.Ty P := Classical.arbitrary _
  let typeOf : ℂ → M.Ty P := fun μ => if h : ∃ ρ, M.xC P ρ (Y₀ : ℂ) = μ then h.choose else ρ₀
  have htype : ∀ ρ, typeOf (M.xC P ρ (Y₀ : ℂ)) = ρ := by
    intro ρ
    have h : ∃ ρ', M.xC P ρ' (Y₀ : ℂ) = M.xC P ρ (Y₀ : ℂ) := ⟨ρ, rfl⟩
    simp only [typeOf, dif_pos h]
    exact hY₀ h.choose_spec
  let QQ : M.Ty P → (Wq →L[ℂ] Wq) := fun ρ => ∑ i ∈ Finset.univ.filter (fun i => typeOf (lam i) = ρ), rk1 (b i)
  have hQapply : ∀ ρ v, QQ ρ v = ∑ i ∈ Finset.univ.filter (fun i => typeOf (lam i) = ρ), ⟪b i, v⟫_ℂ • b i := by
    intro ρ v
    simp only [QQ, ContinuousLinearMap.sum_apply, rankOneInnerOperator_apply]
  have hon : ∀ i j, ⟪b i, b j⟫_ℂ = if i = j then 1 else 0 := fun i j => by
    rw [orthonormal_iff_ite.mp b.orthonormal i j]
  have hcoef : ∀ (s : Finset (Fin n)) (v : Wq) (j : Fin n),
      ⟪b j, ∑ i ∈ s, ⟪b i, v⟫_ℂ • b i⟫_ℂ = if j ∈ s then ⟪b j, v⟫_ℂ else 0 := by
    intro s v j
    rw [inner_sum]
    simp only [inner_smul_right, hon, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  refine ⟨QQ, ?_, ?_, ?_, ?_⟩
  ·
    intro ρ σ
    ext v
    rw [ContinuousLinearMap.comp_apply, hQapply, hQapply]
    simp only [hcoef, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hρσ
    · subst hρσ
      rw [hQapply]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_filter] at hi
      rw [if_pos hi.2]
    · simp only [ContinuousLinearMap.zero_apply]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_filter] at hi
      rw [if_neg (fun h => hρσ (hi.2.symm.trans h)), zero_smul]
  ·
    ext v
    rw [ContinuousLinearMap.sum_apply, ContinuousLinearMap.one_apply]
    simp only [hQapply]
    rw [Finset.sum_fiberwise (Finset.univ) (fun i => typeOf (lam i)) (fun i => ⟪b i, v⟫_ℂ • b i)]
    exact b.sum_repr' v
  ·
    intro ρ v w
    rw [hQapply, hQapply, sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, inner_smul_right, inner_conj_symm]
    ring
  ·
    intro f Φ q
    have hq : Tz P.k P.r Bs.z * Tz P.k P.r Bs.z' < Complex.normSq q.1.2 := by rw [← hTT]; exact q.2.2
    set g := NF.muZ P.k P.r Bs.μsec q.1.2
    have hx : (q.1.1, g) ∈ DomR P.k P.r Bs.z Bs.z' :=
      Formalism.FourierDecayAlt.P.NFRadRedA.mem_domR hz hz' hsec.1 (q := q.1) ⟨q.2.1, hq⟩
    have hBg : IsFrameOf P.k P.r [g⁻¹ *ᵥ Bs.z, Bs.z'] Bs₀ := frame_const hsec hζ₀ hB1 hq

    let N : Finset ℂ := Finset.univ.image (fun ρ => M.xC P ρ (Y₀ : ℂ)) ∪ Finset.univ.image (fun i => ((lam i : ℝ) : ℂ))
    let rv : ℂ → ℂ := fun μ => f (typeOf μ)
    set p := Lagrange.interpolate N id rv with hpdef
    have hpN : ∀ μ ∈ N, p.eval μ = f (typeOf μ) := by
      intro μ hμ
      have h := Lagrange.eval_interpolate_at_node rv (Set.injOn_id _) hμ
      simpa only [id] using h
    have hpx : ∀ ρ, p.eval (M.xC P ρ (Y₀ : ℂ)) = f ρ := by
      intro ρ
      rw [hpN _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ ρ))), htype]
    have hpl : ∀ i, p.eval ((lam i : ℝ) : ℂ) = f (typeOf (lam i)) :=
      fun i => hpN _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have hκ : d.κ f = Polynomial.aeval (d.x (Y₀ : ℂ)) p := kappa_aeval d (Y₀ : ℂ) p f hpx
    have hx1 : fstAlg _ (d.x (Y₀ : ℂ)) = X.fn 5 * X.t (Y₀ : ℂ) 1 1 := by
      have h : d.x (Y₀ : ℂ) = d.L.GGi * X.QQ (Y₀ : ℂ) 1 1 := by
        rw [hQ]
        simp only [NFData.QQ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_fin_one, Matrix.empty_val', Matrix.cons_val_zero]
        rw [← mul_assoc, d.L.GGi_GG, one_mul]
      rw [h, hL.2.2.2.2.2.2.2.2.2.2.2.1]
      rfl
    have hfst : (d.κ f).1 = Polynomial.aeval (X.fn 5 * X.t (Y₀ : ℂ) 1 1) p := by
      rw [← hx1, Polynomial.aeval_algHom_apply, hκ]
      rfl
    have hact : ∀ (Ψ : RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π') (v : Wq),
        (((X.fn 5 * X.t (Y₀ : ℂ) 1 1) Ψ : RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π') : Fn P.k P.r (Wq →L[ℂ] Wp)) q.1.1 g v =
          (Ψ : Fn P.k P.r (Wq →L[ℂ] Wp)) q.1.1 g (C v) := by
      intro Ψ v
      rw [diagonal_transfer_action X hz hz' hπ'r hπ'c hx Bs₀ hBg (Y₀ : ℂ) Ψ v]
      congr 2
      rw [hCdef, hw0]
      push_cast
      ring_nf
    have haev : ∀ v : Wq, Polynomial.aeval C p v = ∑ ρ, f ρ • QQ ρ v := by
      intro v
      conv_lhs => rw [← b.sum_repr' v]
      rw [map_sum]
      have hb : ∀ i, Polynomial.aeval C p (⟪b i, v⟫_ℂ • b i) = (f (typeOf (lam i)) * ⟪b i, v⟫_ℂ) • b i := by
        intro i
        have hev : Module.End.HasEigenvector C ((lam i : ℝ) : ℂ) (b i) := hC.hasEigenvector_eigenvectorBasis hn.symm i
        rw [map_smul, Module.End.aeval_apply_of_hasEigenvector hev, hpl, smul_smul, mul_comm]
      simp only [hb, hQapply, Finset.smul_sum, smul_smul]
      rw [← Finset.sum_fiberwise (Finset.univ) (fun i => typeOf (lam i))
        (fun i => (f (typeOf (lam i)) * ⟪b i, v⟫_ℂ) • b i)]
      refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_filter] at hi
      rw [hi.2]
    refine ContinuousLinearMap.ext fun v => ?_
    rw [hfst, ContinuousLinearMap.comp_apply, aeval_act _ C hact p Φ v, haev v]
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
