-- Prove2me | solution 1 for GlobalTheory.SiegTwo.IsU.ep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:35:20.300392+00:00
-- url     : https://prove2.me/submissions/ab0b1fff-29fe-479d-9a87-536061f36a8f

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_1d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableAtGP
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitQExpansionCoeffsIntegral
import Definitions.hex_db.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitQExpansionCoefficients
import Definitions.hex_30.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerAnEqSiegelUnitOnComplex
import Definitions.hex_43.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisActionSiegelUnitInTower
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinsupp
import Theorems.hex_c4.hex_93.Thm_GlobalTheory_SiegTwo_hol_frac
import Theorems.hex_87.hex_9e.Thm_GlobalTheory_SiegTwo_IsU_one
import Theorems.hex_4b.hex_67.Thm_GlobalTheory_SiegTwo_IsU_mul
import Theorems.hex_fa.hex_cc.Thm_GlobalTheory_SiegTwo_IsU_lin
import Theorems.hex_21.hex_77.Thm_GlobalTheory_SiegTwo_dc_mul_lin
import Theorems.hex_6a.hex_1b.Thm_GlobalTheory_SiegTwo_lam_locUnif
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_26.hex_d8.Thm_GlobalTheory_QFam_HasQ_coeff_unique
import Theorems.hex_e6.hex_04.Thm_GlobalTheory_QFam_HasQ_const_mul
import Theorems.hex_57.hex_ca.Thm_GlobalTheory_SiegQ_Good_lin
import Theorems.hex_fc.hex_44.Thm_GlobalTheory_SiegQ_ep_ne_zero
import Theorems.hex_6d.hex_56.Thm_GlobalTheory_SiegQ_ep_zero
import Theorems.hex_9f.hex_cf.Thm_GlobalTheory_SiegQ_hasQ_tc
import Theorems.hex_b7.hex_36.Thm_GlobalTheory_Sieg_DlogOne_LD_mul
import Theorems.hex_bf.hex_9d.Thm_GlobalTheory_Sieg_Gal_Cj_mul
import Theorems.hex_46.hex_06.Thm_GlobalTheory_Sieg_Gal_Rel_mul
import Theorems.hex_36.hex_02.Thm_GlobalTheory_Sieg_Gal_Rel_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open GlobalTheory.Sieg GlobalTheory.QFam GlobalTheory.SiegQ GlobalTheory.Sieg.DlogOne GlobalTheory.Sieg.Model Filter
open GlobalTheory GlobalTheory.SiegTwo
variable {M : ℕ} {A : ℤ} {v : ℂ}
namespace GlobalTheory.SiegTwo
namespace IsU
theorem _root_.solution (hM : 0 < M) (hv : ‖v‖ = 1) {j : ℤ} {e : ℕ} (he : 0 < e) (hd : (M : ℤ) ∣ e - A * j) :
    IsU M A v (ep M (v ^ j) e) (fun z => -j * lam M (v ^ j) e z) := by
  have hw : ‖v ^ j‖ ≤ 1 := by simp [hv]
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  set w := v ^ j with hwd
  have h := (ep_locUnif hM hw he).tendstoLocallyUniformlyOn_finsetRange
  have h' := lam_locUnif hM hw he
  set F : ℕ → ℂ → ℂ := fun N z => ∏ m ∈ Finset.range N, (1 - w * z ^ (e + m * M)) with hF
  set G : ℕ → ℂ → ℂ := fun N z => ∑ m ∈ Finset.range N, w * z ^ (e + m * M) / (1 - w * z ^ (e + m * M)) with hG
  have e1 : ∀ N, F (N + 1) = fun z => F N z * (1 - w * z ^ (e + N * M)) := fun N => by
    funext z; simp only [hF, Finset.prod_range_succ]
  have e2 : ∀ N, (fun z => -j * G (N + 1) z) =
      fun z => -j * G N z + -j * (w * z ^ (e + N * M) / (1 - w * z ^ (e + N * M))) := fun N => by
    funext z; simp only [hG, Finset.sum_range_succ, mul_add]
  have hg : ∀ N, IsU M A v (F N) (fun z => -j * G N z) := fun N => by
    induction N with
    | zero => simpa [hF, hG] using IsU.one
    | succ N ih =>
      rw [e1, e2]
      refine ih.mul hv0 (IsU.lin hv (by omega) ?_)
      have := dvd_add hd (dvd_mul_left (M : ℤ) N)
      rwa [show e - A * j + N * (M : ℤ) = ((e + N * M : ℕ) : ℤ) - A * j by push_cast; ring] at this
  have hGd : ∀ N, Hol (G N) := fun N => DifferentiableOn.fun_sum fun m _ => hol_frac hw (by omega)
  have d1 : Hol (SiegQ.ep M w e) := h.differentiableOn (.of_forall fun N => (hg N).dU) Metric.isOpen_ball
  have d2 : Hol (lam M w e) := h'.differentiableOn (.of_forall hGd) Metric.isOpen_ball
  refine ⟨d1, d2.const_mul _, fun z hz => ep_ne_zero hM hw he hz, ep_zero M w he, ?_, fun n => ?_⟩
  · have : ∀ m : ℕ, (0 : ℂ) ^ (e + m * M) = 0 := fun m => zero_pow (by omega)
    simp [lam, this]
  have t1 : ∀ i, Tendsto (fun N => tc (F N) i) atTop (𝓝 (tc (SiegQ.ep M w e) i)) := fun i =>
    (tendsto_iteratedDeriv i h fun N => (hg N).dU).const_mul _
  have t2 : ∀ i, Tendsto (fun N => tc (G N) i) atTop (𝓝 (tc (lam M w e) i)) := fun i =>
    (tendsto_iteratedDeriv i h' hGd).const_mul _
  have cm : ∀ {H : ℂ → ℂ}, Hol H → ∀ i, tc (fun z => -j * H z) i = -j * tc H i := fun {H} hH i =>
    congrFun (HasQ.coeff_unique one_pos (hasQ_tc (hH.const_mul _) one_pos) ((hasQ_tc hH one_pos).const_mul (-j))) i
  have ht : Tendsto (fun N => dc (F N) (fun z => -j * G N z) n) atTop
      (𝓝 (dc (SiegQ.ep M w e) (fun z => -j * lam M w e z) n)) := by
    refine (t1 n).prodMk_nhds ?_
    simp only [tc_mul d1 (d2.const_mul _), fun N => tc_mul (hg N).dU (hg N).dL, conv, cm d2, fun N => cm (hGd N)]
    exact tendsto_finset_sum _ fun p _ => (t1 _).mul ((t2 _).const_mul _)
  have hs : ∀ N, n ≤ N → dc (F N) (fun z => -j * G N z) n = dc (F n) (fun z => -j * G n z) n := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => rfl
    | succ N hN ih => rw [e1, e2, dc_mul_lin (hg N).dU (hg N).dL hw _ (by nlinarith), ih]
  rw [tendsto_nhds_unique ht (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop n] with N hN using (hs N hN).symm))]
  exact (hg n).mem n
end IsU
end GlobalTheory.SiegTwo
