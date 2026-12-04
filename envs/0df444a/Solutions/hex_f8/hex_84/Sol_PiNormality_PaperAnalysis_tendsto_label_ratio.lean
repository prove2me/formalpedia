-- Prove2me | solution 1 for PiNormality.PaperAnalysis.tendsto_label_ratio
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T08:39:02.768829+00:00
-- url     : https://prove2.me/submissions/2871109d-1aca-4546-a153-89b28a4de283

import Mathlib
import Definitions.hex_52.hex_12.Def_OAIQ068A009
import Definitions.hex_0e.hex_bd.Def_OAIQ068A017
import Theorems.hex_30.hex_77.Thm_PiNormality_PaperAnalysis_simplex_asymptotics
namespace OAI

namespace PiExponent

open scoped BigOperators

namespace InterpolationMatrix











end InterpolationMatrix

namespace MatrixArithmetic





































theorem ceil_log_weight_pos {q : ℕ} (hq : 2 ≤ q) :
    0 < (⌈Real.log (q : ℝ)⌉₊ : ℝ) := by
  have hqR : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  exact lt_of_lt_of_le (Real.log_pos hqR) (Nat.le_ceil _)





























end MatrixArithmetic

end PiExponent

end OAI

namespace OAI

open Filter Topology

namespace PiExponent



theorem tendsto_natFloor_affine_div {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun x : ℝ => (⌊a * x + b⌋₊ : ℝ) / x) atTop (𝓝 a) := by
  have hy : Tendsto (fun x : ℝ => a * x + b) atTop atTop :=
    tendsto_atTop_add_const_right atTop b (Tendsto.const_mul_atTop ha tendsto_id)
  have hratio : Tendsto (fun x : ℝ => (a * x + b) / x) atTop (𝓝 a) := by
    have h : Tendsto (fun x : ℝ => a + b * x⁻¹) atTop (𝓝 (a + b * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)))
    simp only [mul_zero, add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    field_simp
  have h := (tendsto_nat_floor_div_atTop.comp hy).mul hratio
  simp only [one_mul] at h
  apply h.congr'
  filter_upwards [hy.eventually (eventually_gt_atTop (0 : ℝ))] with x hx
  change (⌊a * x + b⌋₊ : ℝ) / (a * x + b) * ((a * x + b) / x) = _
  field_simp





end PiExponent

end OAI
open scoped BigOperators Topology
open Filter Topology Asymptotics OAI OAI.PiExponent
open PiNormality.PaperAnalysis
theorem solution {m : ℕ} (K : ℕ) (v0 theta : ℚ)
    (q : Fin m → ℕ) {A w0 : ℝ} (hK : 0<K) (hv : 0<v0) (hθ : 0<theta)
    (hq : ∀ i, 2≤q i) (hA : 0<A) (hw : 0<w0) :
    Tendsto (fun H : ℝ => (K:ℝ)*(1+(⌊H/w0⌋₊:ℝ))*
      ((realWeightedSimplex (MatrixArithmetic.logWeights q) (A*H)).card:ℝ) /
      MatrixCounting.rowCount K v0 theta q H) atTop
      (𝓝 (((m:ℝ)+1)*(v0:ℝ)*A^m/(w0*(theta:ℝ)^m))) := by
  obtain ⟨hM,hN,_⟩ := simplex_asymptotics K v0 theta q hK hv hθ hq hA
  have hfloor := tendsto_natFloor_affine_div (inv_pos.mpr hw) 0
  have hfrac : Tendsto (fun H : ℝ => (1+(⌊H/w0⌋₊:ℝ))/H) atTop (𝓝 w0⁻¹) := by
    have hh := (tendsto_inv_atTop_zero (𝕜:=ℝ)).add hfloor
    simpa only [zero_add,add_zero,add_div,one_div,div_eq_mul_inv,mul_comm w0⁻¹,add_mul,one_mul] using hh
  have hP : 0 < ∏ i, MatrixArithmetic.logWeights q i :=
    Finset.prod_pos (fun i _ => MatrixArithmetic.ceil_log_weight_pos (hq i))
  have hKR : 0 < (K:ℝ) := by exact_mod_cast hK
  have hvR : 0 < (v0:ℝ) := by exact_mod_cast hv
  have hθR : 0 < (theta:ℝ) := by exact_mod_cast hθ
  have hden : 0 < (K:ℝ)*(theta:ℝ)^m /
      (((m+1).factorial:ℝ)*(v0:ℝ)*∏ i, MatrixArithmetic.logWeights q i) := by positivity
  have h := ((hfrac.const_mul (K:ℝ)).mul hN).div hM hden.ne'
  have hc : (K:ℝ)*w0⁻¹*(A^m / ((m.factorial:ℝ)*∏ i, MatrixArithmetic.logWeights q i)) /
      ((K:ℝ)*(theta:ℝ)^m/(((m+1).factorial:ℝ)*(v0:ℝ)*∏ i, MatrixArithmetic.logWeights q i)) =
      ((m:ℝ)+1)*(v0:ℝ)*A^m/(w0*(theta:ℝ)^m) := by
    simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp [hKR.ne',hP.ne',hθR.ne',hw.ne',hvR.ne',Nat.factorial_ne_zero]
  rw [hc] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with H hH
  simp only [Pi.div_apply,pow_succ]
  field_simp [hH.ne']
