-- Prove2me | solution 1 for SparseSDP.TwoSided.corollary_7_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T14:12:17.730945+00:00
-- url     : https://prove2.me/submissions/6cb3afcb-1c22-4205-860f-048c0a998333

import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Definitions.hex_ff.hex_66.Def_SparseSDP_TwoSided_Trajectory
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace SparseSDP.TwoSided
lemma ofReal_psd {ι : Type} [Fintype ι] [DecidableEq ι]
    {Y : Matrix ι ι ℝ} (hY : Y.PosSemidef) :
    (Y.map (fun x : ℝ => (x : ℂ))).PosSemidef := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hY.nonneg
  rw [hB]
  change ((Bᴴ * B).map (fun x : ℝ => (x : ℂ))).PosSemidef
  have he : (Bᴴ * B).map (fun x : ℝ => (x : ℂ)) =
      (B.map (fun x : ℝ => (x : ℂ)))ᴴ * B.map (fun x : ℝ => (x : ℂ)) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.ofReal_mul]
  rw [he]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma real_trace_holder {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A B : Matrix ι ι ℝ) (a : ℝ) (ha : 0 < a) (hA : A.IsHermitian) (hAn : ‖A‖ ≤ a) :
    |hs A B| ≤ a * WildeQIT.traceNorm (B.map (fun x : ℝ => (x : ℂ))) := by
  let D := (1/a : ℝ) • A
  have hDn : ‖D‖ ≤ 1 := by
    dsimp only [D]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr ha)]
    calc (1/a)*‖A‖ ≤ (1/a)*a := mul_le_mul_of_nonneg_left hAn (by positivity)
         _ = 1 := one_div_mul_cancel (ne_of_gt ha)
  have hD : Dᴴ*D ≤ 1 := by
    have hh : Dᴴ*D ≤ algebraMap ℝ (Matrix ι ι ℝ) (1:ℝ) := by
      apply le_algebraMap_of_spectrum_le (R := ℝ) (ha := isHermitian_conjTranspose_mul_self D)
      intro μ hμ
      have hn := spectrum.norm_le_norm_of_mem hμ
      have hm := norm_mul_le Dᴴ D
      rw [← Matrix.star_eq_conjTranspose, norm_star] at hm
      rw [Real.norm_eq_abs, ← Matrix.star_eq_conjTranspose] at hn
      nlinarith [le_abs_self μ, norm_nonneg D]
    simpa using hh

  let E := D.map (fun x : ℝ => (x : ℂ))
  have hE : Eᴴ*E ≤ 1 := by
    apply Matrix.le_iff.mpr
    have hp := ofReal_psd (Matrix.le_iff.mp hD)
    have he : (1-Dᴴ*D).map (fun x : ℝ => (x : ℂ)) = 1-Eᴴ*E := by
      ext i j
      simp [E, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        apply_ite, Complex.ofReal_mul]
    rwa [he] at hp
  have ht := (BenyOreshkov.AQEC.traceNorm_dual (B.map (fun x : ℝ => (x : ℂ)))).2 E hE
  have htr : ((B.map (fun x : ℝ => (x : ℂ))) * E).trace =
      ((1/a * hs A B : ℝ) : ℂ) := by
    have hm : (B.map (fun x : ℝ => (x : ℂ))) * E =
        (B*D).map (fun x : ℝ => (x : ℂ)) := by
      ext i j
      simp [E, Matrix.mul_apply, Complex.ofReal_mul]
    rw [hm]
    simp only [Matrix.trace, Matrix.diag, Matrix.map_apply, ← Complex.ofReal_sum]
    congr 1
    change (B*D).trace = 1/a * hs A B
    rw [Matrix.trace_mul_comm]
    dsimp only [D]
    rw [Matrix.smul_mul, Matrix.trace_smul]
    simp only [hs,hA.eq,RCLike.re_to_real,smul_eq_mul]
  rw [htr, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (one_div_pos.mpr ha)] at ht
  have hh := (div_le_iff₀ ha).mp
    (show |hs A B|/a ≤ WildeQIT.traceNorm (B.map (fun x : ℝ => (x : ℂ))) by
      simpa only [one_div_mul_eq_div] using ht)
  simpa only [mul_comm] using hh
end SparseSDP.TwoSided

namespace SparseSDP.TwoSided
lemma hs_sub_r {d : ℕ} (A X Y : Mat d) : hs A (X-Y)=hs A X-hs A Y := by
  simp [hs,Matrix.mul_sub]
lemma hs_smul_r {d : ℕ} (a : ℝ) (A X : Mat d) : hs A (a • X)=a*hs A X := by
  simp [hs,Matrix.mul_smul,Matrix.trace_smul]
end SparseSDP.TwoSided

open SparseSDP.TwoSided in
theorem solution {d k : ℕ} [NeZero d] [NeZero k] (M : Fin k → Mat d)
    (R r ω η : ℝ) (rs : List (Round d k)) (T : ℕ) (hlen : rs.length=T) (hT : 1 ≤ T)
    (hM : ∀ j, (M j).IsHermitian) (hn : ∀ j, ‖M j‖ ≤ ω)
    (hR : 0<R) (hr : 0<r) (hω : 0<ω)
    (he : ∀ p ∈ rs.zipIdx, WildeQIT.traceNorm
      ((rhoTil p.1-rhoEx M r η rs p.2 p.1).map (fun x : ℝ => (x : ℂ))) ≤ 1/(T:ℝ)) :
    sumR rs (fun t x => |hs (gain M r x) (R • rhoEx M r η rs t x-Xtil R x)|) ≤ R*r*ω := by
  have hpoint : ∀ p ∈ rs.zipIdx,
      |hs (gain M r p.1) (R • rhoEx M r η rs p.2 p.1-Xtil R p.1)| ≤ R*r*ω/(T:ℝ) := by
    intro p hp
    have hgn : ‖gain M r p.1‖ ≤ r*ω := by
      rw [gain,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
      exact mul_le_mul_of_nonneg_left (hn _) hr.le
    have hgH : (gain M r p.1).IsHermitian := (hM _).smul (IsSelfAdjoint.all _)
    have hh := real_trace_holder (gain M r p.1) (rhoTil p.1-rhoEx M r η rs p.2 p.1)
      (r*ω) (mul_pos hr hω) hgH hgn
    have hid : hs (gain M r p.1) (R • rhoEx M r η rs p.2 p.1-Xtil R p.1) =
        -R*hs (gain M r p.1) (rhoTil p.1-rhoEx M r η rs p.2 p.1) := by
      rw [Xtil,hs_sub_r,hs_smul_r,hs_smul_r,hs_sub_r]
      ring
    rw [hid,abs_mul,abs_neg,abs_of_pos hR]
    calc
      _ ≤ R*((r*ω)*WildeQIT.traceNorm
          ((rhoTil p.1-rhoEx M r η rs p.2 p.1).map (fun x : ℝ => (x : ℂ)))) :=
        mul_le_mul_of_nonneg_left hh hR.le
      _ ≤ R*((r*ω)*(1/(T:ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (he p hp) (mul_pos hr hω).le) hR.le
      _ = _ := by ring
  unfold sumR
  have hsum := List.sum_le_sum hpoint
  have ht0 : (T:ℝ) ≠ 0 := by exact_mod_cast (by omega : T ≠ 0)
  have hconst : (rs.zipIdx.map (fun _ => R*r*ω/(T:ℝ))).sum = R*r*ω := by
    have hm : rs.zipIdx.map (fun _ => R*r*ω/(T:ℝ)) =
        List.replicate rs.length (R*r*ω/(T:ℝ)) := by simpa using List.map_const
    rw [hm,List.sum_replicate,hlen]
    rw [nsmul_eq_mul]
    field_simp
  exact hsum.trans_eq hconst

