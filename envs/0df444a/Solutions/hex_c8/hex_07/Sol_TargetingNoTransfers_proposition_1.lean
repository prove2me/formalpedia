-- Prove2me | solution 1 for TargetingNoTransfers.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:43:31.773468+00:00
-- url     : https://prove2.me/submissions/8fce8d40-729a-4aaf-b556-d1479cdd97c7

import Definitions.hex_87.hex_63.Def_TargetingNoTransfers_Problem1

open MeasureTheory TargetingNoTransfers
open scoped BigOperators

theorem solution {N : ℕ} (V : Set (Pt N)) (F : Measure (Pt N)) (s : Pt N) (hN : 2 ≤ N)
    (hF : IsValueModel V F) (hs : ∀ i, 0 < s i) :
    ∃ ηbar : ℝ, 0 < ηbar ∧ ∀ η : ℝ, 0 < η → η ≤ ηbar →
      ∀ y : Pt N → Pt N, FeasibleOrig V F (η • s) y → ∀ v ∈ V, ∑ i, y v i < 1 := by
  classical
  obtain ⟨hprob, horth, hb, hconc, _, hmass⟩ := hF
  letI := hprob
  have hvAE : ∀ᵐ v ∂F, v ∈ V := ae_iff.mpr hconc
  obtain ⟨M, hM, hbound⟩ := hb.exists_pos_norm_lt
  have coord (v : Pt N) (hv : v ∈ V) (i : Fin N) : v i ≤ M :=
    (le_abs_self _).trans ((PiLp.norm_apply_le v i).trans (hbound v hv).le)
  let E (i : Fin N) := ∫ v : Pt N, v i ∂F
  have hint (i : Fin N) : Integrable (fun v : Pt N => v i) F := by
    apply Integrable.of_bound (by fun_prop) M
    filter_upwards [hvAE] with v hv
    exact (PiLp.norm_apply_le v i).trans (hbound v hv).le
  have hE (i : Fin N) : 0 < E i := by
    apply (integral_pos_iff_support_of_nonneg_ae (hvAE.mono (fun v hv => horth hv i)) (hint i)).2
    exact (hmass i).trans_le (measure_mono (fun v hv => ne_of_gt hv))
  let K (i : Fin N) := (∑ j, M * s j) / E i
  have hK (i : Fin N) : 0 ≤ K i := div_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg hM.le (hs j).le) (hE i).le
  have hsum : 0 ≤ ∑ i, K i := Finset.sum_nonneg fun i _ => hK i
  refine ⟨1 / (1 + ∑ i, K i), by positivity, ?_⟩
  intro η hη hsmall y hy v hv
  obtain ⟨hn, hic, hsup⟩ := hy
  have hi (i : Fin N) : y v i ≤ η * K i := by
    have hp : ∀ᵐ t ∂F, t i * y v i ≤ ∑ j, M * y t j := by
      filter_upwards [hvAE] with t ht
      calc
        t i * y v i ≤ dot t (y v) :=
          Finset.single_le_sum (fun j _ => mul_nonneg (horth ht j) (hn v hv j)) (Finset.mem_univ i)
        _ ≤ dot t (y t) := hic t ht v hv
        _ ≤ _ := Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (coord t ht j) (hn t ht j))
    have hh := integral_mono_ae ((hint i).mul_const _) (integrable_finsetSum _ (fun j _ => ((hsup j).1.const_mul M))) hp
    rw [integral_mul_const, integral_finsetSum] at hh
    · simp_rw [integral_const_mul] at hh
      have hh' : E i * y v i ≤ ∑ j, M * (η * s j) :=
        hh.trans (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hsup j).2 hM.le)
      have eq : (∑ j, M * (η * s j)) = η * ∑ j, M * s j := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
      rw [eq] at hh'
      dsimp only [K]
      rw [← mul_div_assoc, le_div_iff₀ (hE i), mul_comm]
      exact hh'
    · exact fun j _ => (hsup j).1.const_mul M
  have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hi i)
  rw [← Finset.mul_sum] at hh
  apply hh.trans_lt
  have := (le_div_iff₀ (by linarith : 0 < 1 + ∑ i, K i)).mp hsmall
  linarith
