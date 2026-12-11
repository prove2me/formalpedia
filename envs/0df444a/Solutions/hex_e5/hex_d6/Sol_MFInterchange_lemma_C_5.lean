-- Prove2me | solution 1 for MFInterchange.lemma_C_5
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T03:47:42.601415+00:00
-- url     : https://prove2.me/submissions/24e771c1-2468-4931-a5fb-f9312b759173

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy
import Theorems.hex_82.hex_6f.Thm_MFInterchange_corollary_C_4
import Theorems.hex_a9.hex_fc.Thm_MFInterchange_F0_lattice_approx
import Theorems.hex_3b.hex_42.Thm_MFInterchange_piBeta_pos_sum_one

open Matrix Filter Topology

namespace C5Aux
open MFInterchange

private theorem row_bounded {d n : ℕ} (lam : Omega d n) (i : ℕ) :
    lam.val.rowLen i ≤ n := by
  calc
    _ = (lam.val.row i).card := lam.val.rowLen_eq_card
    _ ≤ lam.val.card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = n := lam.property.1

/-- With the lower rows fixed, comparing top-row lengths compares the entire
shapes. Equal total size forces the two shapes to agree. -/
private theorem eq_of_lower_rows {d n : ℕ} (lam mu : Omega (d+1) n)
    (ht : lam.val.rowLen 0 ≤ mu.val.rowLen 0)
    (hr : ∀ i : Fin d, lam.val.rowLen (i.val+1) = mu.val.rowLen (i.val+1)) :
    lam = mu := by
  apply Subtype.ext
  apply YoungDiagram.ext
  apply Finset.eq_of_subset_of_card_le _ (by
    change mu.val.card ≤ lam.val.card
    rw [mu.property.1,lam.property.1])
  rintro ⟨i,j⟩ hij
  change (i,j) ∈ mu.val
  have hu : (i,j) ∈ lam.val := hij
  have hj := YoungDiagram.mem_iff_lt_rowLen.mp hu
  apply YoungDiagram.mem_iff_lt_rowLen.mpr
  cases i with
  | zero => exact hj.trans_le ht
  | succ k =>
    have h0 := YoungDiagram.mem_iff_lt_colLen.mp (lam.val.up_left_mem le_rfl (Nat.zero_le j) hu)
    have hd := lam.property.2
    exact (hr ⟨k,by omega⟩) ▸ hj

/-- The state-count bound in Lemma D.4, valid for every positive local
dimension and every number of boxes. Encode the lower rows in base n+1. -/
theorem young_graph_vertex_count (d n : ℕ) (hd : 1 ≤ d) :
    Fintype.card (Omega d n) ≤ (n+1)^(d-1) := by
  cases d with
  | zero => omega
  | succ d =>
    let f (lam : Omega (d+1) n) (i : Fin d) : Fin (n+1) :=
      ⟨lam.val.rowLen (i.val+1),Nat.lt_succ_of_le (row_bounded lam _)⟩
    have hf : Function.Injective f := by
      intro lam mu he
      have hr (i : Fin d) : lam.val.rowLen (i.val+1) = mu.val.rowLen (i.val+1) :=
        congrArg Fin.val (congrFun he i)
      rcases le_total (lam.val.rowLen 0) (mu.val.rowLen 0) with h | h
      · exact eq_of_lower_rows lam mu h hr
      · exact (eq_of_lower_rows mu lam h fun i => (hr i).symm).symm
    simpa using Fintype.card_le_of_injective f hf

theorem est {ι : Type} [Fintype ι] (π F : ι → ℝ) (F0 K n L c1 C : ℝ) (lam : ι)
    (hpos : ∀ i, 0 < π i) (hsum : ∑ i, π i = 1) (hn0 : 0 < n) (hK : 0 < K)
    (hC4 : ∀ i j, π i ≤ K * Real.exp (n * (F i - F j)) * π j)
    (hFle : ∀ i, F i ≤ F0) (μ : ι) (hμ : n * (F0 - F μ) ≤ C * L)
    (hK1 : K ≤ Real.exp (c1 * L)) (hck : (Fintype.card ι : ℝ) * K ≤ Real.exp (c1 * L))
    (hCL : 0 ≤ C * L) :
    Real.exp (n * (F lam - F0) - (c1 + C) * L) ≤ π lam ∧
      π lam ≤ Real.exp ((c1 + C) * L + n * (F lam - F0)) := by
  constructor
  · have h1 : (1:ℝ) ≤ Fintype.card ι * (K * Real.exp (-(n * (F lam - F0)))) * π lam := by
      calc (1:ℝ) = ∑ η, π η := hsum.symm
        _ ≤ ∑ η : ι, K * Real.exp (-(n * (F lam - F0))) * π lam := by
          apply Finset.sum_le_sum
          intro η _
          refine (hC4 η lam).trans ?_
          gcongr
          · exact (hpos _).le
          · nlinarith [mul_le_mul_of_nonneg_left (hFle η) hn0.le]
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have h2 : (1:ℝ) ≤ Real.exp (c1 * L) * Real.exp (-(n * (F lam - F0))) * π lam := by
      refine h1.trans ?_
      rw [← mul_assoc (Fintype.card ι : ℝ)]
      gcongr
      exact (hpos lam).le
    have h3 : Real.exp (n * (F lam - F0) - c1 * L) ≤ π lam := by
      have : Real.exp (n * (F lam - F0) - c1 * L) *
          (Real.exp (c1 * L) * Real.exp (-(n * (F lam - F0)))) = 1 := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf; exact Real.exp_zero
      nlinarith [Real.exp_pos (n * (F lam - F0) - c1 * L)]
    exact le_trans (Real.exp_le_exp.2 (by linarith)) h3
  · have hμ1 : π μ ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (fun η _ => (hpos η).le) (Finset.mem_univ μ)
    calc π lam ≤ K * Real.exp (n * (F lam - F μ)) * π μ := hC4 lam μ
      _ ≤ Real.exp (c1 * L) * Real.exp (n * (F lam - F0) + C * L) * 1 := by
          gcongr
          · exact (hpos _).le
          · linarith
      _ = Real.exp ((c1 + C) * L + n * (F lam - F0)) := by
          rw [mul_one, ← Real.exp_add]; ring_nf


noncomputable def c1 (d : ℕ) (β : ℝ) : ℝ :=
  β * ((d:ℝ) - 1) / Real.log 2 + 2 * d + ((d * (d - 1) : ℕ) : ℝ) * (Real.log d / Real.log 2 + 1)
    + 2 * ((d:ℝ) - 1)

noncomputable def Kn (d n : ℕ) (β : ℝ) : ℝ :=
  Real.exp (β * ((d : ℝ) - 1)) * ((n : ℝ) + 1) ^ d * ((n : ℝ) + d) ^ (d * (d - 1))

theorem c1_nonneg (d : ℕ) (hd : 2 ≤ d) (β : ℝ) (hβ : 0 < β) : 0 ≤ c1 d β := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hld : 0 ≤ Real.log d := Real.log_nonneg hd1
  have : 0 ≤ β * ((d:ℝ) - 1) / Real.log 2 := div_nonneg (mul_nonneg hβ.le (by linarith)) l2.le
  have : 0 ≤ ((d * (d - 1) : ℕ) : ℝ) * (Real.log d / Real.log 2 + 1) :=
    mul_nonneg (Nat.cast_nonneg _) (by positivity)
  have : (0:ℝ) ≤ d - 1 := by linarith
  unfold c1
  positivity

theorem Kn_pos (d n : ℕ) (hd : 2 ≤ d) (β : ℝ) : 0 < Kn d n β := by
  have : (0:ℝ) < (n:ℝ) + d := by
    have : (2:ℝ) ≤ d := by exact_mod_cast hd
    positivity
  unfold Kn; positivity

theorem log1_le (n : ℕ) (hn : 2 ≤ n) : Real.log ((n:ℝ) + 1) ≤ 2 * Real.log n := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  rw [← Real.log_rpow hn0]
  apply Real.log_le_log (by positivity)
  rw [show ((n:ℝ) ^ (2:ℝ)) = n * n by rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]; ring]
  nlinarith

theorem log2_le (d n : ℕ) (hd : 2 ≤ d) (hn : 2 ≤ n) :
    Real.log ((n:ℝ) + d) ≤ (Real.log d / Real.log 2 + 1) * Real.log n := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hd2 : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hld : 0 ≤ Real.log d := Real.log_nonneg (by linarith)
  have hL2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2
  have hle : (n:ℝ) + d ≤ d * n := by
    nlinarith [mul_nonneg (sub_nonneg.2 hd2) (sub_nonneg.2 hn2)]
  have h1 : Real.log ((n:ℝ) + d) ≤ Real.log d + Real.log n := by
    rw [← Real.log_mul (by positivity) hn0.ne']
    exact Real.log_le_log (by positivity) hle
  have h2 : Real.log d ≤ Real.log d / Real.log 2 * Real.log n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ l2]
    exact mul_le_mul_of_nonneg_left hL2 hld
  linarith

theorem log_Kn (d n : ℕ) (hd : 2 ≤ d) (β : ℝ) : Real.log (Kn d n β) = β * ((d : ℝ) - 1) +
    d * Real.log ((n:ℝ) + 1) + ((d * (d - 1) : ℕ) : ℝ) * Real.log ((n:ℝ) + d) := by
  have : (0:ℝ) < (n:ℝ) + d := by
    have : (2:ℝ) ≤ d := by exact_mod_cast hd
    positivity
  unfold Kn
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_pow, Real.log_pow]

theorem logK_le (d n : ℕ) (hd : 2 ≤ d) (hn : 2 ≤ n) (β : ℝ) (hβ : 0 < β) :
    Real.log (Kn d n β) ≤ (c1 d β - 2 * ((d:ℝ) - 1)) * Real.log n := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hL2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2
  have h3 : β * ((d:ℝ) - 1) ≤ β * ((d:ℝ) - 1) / Real.log 2 * Real.log n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ l2]
    exact mul_le_mul_of_nonneg_left hL2 (mul_nonneg hβ.le (by linarith))
  have hdd : (0:ℝ) ≤ ((d * (d - 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hd0 : (0:ℝ) ≤ d := by linarith
  have e1 := mul_le_mul_of_nonneg_left (log1_le n hn) hd0
  have e2 := mul_le_mul_of_nonneg_left (log2_le d n hd hn) hdd
  rw [log_Kn d n hd]
  have : (c1 d β - 2 * ((d:ℝ) - 1)) * Real.log n = β * ((d:ℝ) - 1) / Real.log 2 * Real.log n +
      d * (2 * Real.log n) + ((d * (d - 1) : ℕ) : ℝ) * ((Real.log d / Real.log 2 + 1) * Real.log n) := by
    unfold c1; ring
  rw [this]
  linarith

theorem card_le (d n : ℕ) (hd : 2 ≤ d) (hn : 2 ≤ n) :
    (Fintype.card (MFInterchange.Omega d n) : ℝ) ≤ Real.exp (2 * ((d:ℝ) - 1) * Real.log n) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h := young_graph_vertex_count d n (by omega)
  have h' : (Fintype.card (MFInterchange.Omega d n) : ℝ) ≤ ((n:ℝ) + 1) ^ (d - 1) := by
    exact_mod_cast h
  refine h'.trans ?_
  have h1 : (n:ℝ) + 1 ≤ Real.exp (2 * Real.log n) := by
    rw [show 2 * Real.log n = Real.log n + Real.log n by ring, Real.exp_add, Real.exp_log hn0]
    nlinarith
  calc ((n:ℝ) + 1) ^ (d - 1) ≤ Real.exp (2 * Real.log n) ^ (d - 1) := by gcongr
    _ = Real.exp (2 * ((d:ℝ) - 1) * Real.log n) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast [show 1 ≤ d by omega]; ring

theorem K_bounds (d n : ℕ) (hd : 2 ≤ d) (hn : 2 ≤ n) (β : ℝ) (hβ : 0 < β) :
    Kn d n β ≤ Real.exp (c1 d β * Real.log n) ∧
    (Fintype.card (MFInterchange.Omega d n) : ℝ) * Kn d n β ≤ Real.exp (c1 d β * Real.log n) := by
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hL : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hd0 : (0:ℝ) ≤ 2 * ((d:ℝ) - 1) * Real.log n := by
    have : (0:ℝ) ≤ d - 1 := by linarith
    positivity
  have hK := logK_le d n hd hn β hβ
  have hKpos := Kn_pos d n hd β
  constructor
  · calc Kn d n β = Real.exp (Real.log (Kn d n β)) := (Real.exp_log hKpos).symm
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  · calc (Fintype.card (MFInterchange.Omega d n) : ℝ) * Kn d n β
        ≤ Real.exp (2 * ((d:ℝ) - 1) * Real.log n) * Real.exp (Real.log (Kn d n β)) := by
          rw [Real.exp_log hKpos]; gcongr; exact card_le d n hd hn
      _ = Real.exp (2 * ((d:ℝ) - 1) * Real.log n + Real.log (Kn d n β)) := by rw [Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)

end C5Aux

open MFInterchange

theorem solution (d : ℕ) (hd : 2 ≤ d) (β : ℝ) (hβ : 0 < β) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ lam : Omega d n,
      (n : ℝ) ^ (-c) * Real.exp (n * (Fβ β (xOf lam) - F0 d β)) ≤ piβ β lam ∧
      piβ β lam ≤ (n : ℝ) ^ c * Real.exp (n * (Fβ β (xOf lam) - F0 d β)) ∧
      |Real.log (piβ β lam) - n * (Fβ β (xOf lam) - F0 d β)| ≤ c * Real.log n := by
  obtain ⟨C, hC, hF⟩ := F0_lattice_approx d hd β hβ
  have hc1n := C5Aux.c1_nonneg d hd β hβ
  refine ⟨C5Aux.c1 d β + C, by linarith, fun n hn lam => ?_⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hLpos : 0 < Real.log n := Real.log_pos (by linarith)
  obtain ⟨hK1, hck⟩ := C5Aux.K_bounds d n hd hn β hβ
  obtain ⟨hFle, μ, hμ⟩ := hF n hn
  obtain ⟨hpos, hsum⟩ := piBeta_pos_sum_one d n hd hn β hβ
  have hμ' : (n:ℝ) * (F0 d β - Fβ β (xOf μ)) ≤ C * Real.log n := by
    have := mul_le_mul_of_nonneg_left hμ hn0.le
    rw [mul_sub, mul_div_cancel₀ _ hn0.ne'] at this
    linarith
  have hCL : 0 ≤ C * Real.log n := by positivity
  obtain ⟨hlow, hup⟩ := C5Aux.est (piβ β) (fun η => Fβ β (xOf η)) (F0 d β) (C5Aux.Kn d n β) n
    (Real.log n) (C5Aux.c1 d β) C lam hpos hsum hn0 (C5Aux.Kn_pos d n hd β)
    (fun i j => corollary_C_4 d n hd hn β hβ i j) hFle μ hμ' hK1 hck hCL
  have hrpow : ∀ t : ℝ, (n:ℝ) ^ t = Real.exp (t * Real.log n) := fun t => by
    rw [Real.rpow_def_of_pos hn0, mul_comm]
  refine ⟨?_, ?_, ?_⟩
  · rw [hrpow, ← Real.exp_add]
    convert hlow using 2; ring
  · rw [hrpow, ← Real.exp_add]; exact hup
  · rw [abs_le]
    constructor
    · have := Real.log_le_log (Real.exp_pos _) hlow
      rw [Real.log_exp] at this; linarith
    · have := Real.log_le_log (hpos lam) hup
      rw [Real.log_exp] at this; linarith
