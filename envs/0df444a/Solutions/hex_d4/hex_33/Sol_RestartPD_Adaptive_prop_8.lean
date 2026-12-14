-- Prove2me | solution 1 for RestartPD.Adaptive.prop_8
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:18:32.037338+00:00
-- url     : https://prove2.me/submissions/d66a13cf-7ccb-4a0a-afdd-c5c663b61e11

import Mathlib
import Definitions.hex_d7.hex_b4.Def_RestartPD_Adaptive_Restarts

open RestartPD.Fixed

private theorem gap_nonpos_of_rho_zero {n m : ℕ} {L : Primal n → Dual m → ℝ}
    {X : Set (Primal n)} {Y : Set (Dual m)} (hP : IsPDProblem L X Y)
    {p : Seminorm ℝ (E n m)} {z w : E n m} (hz : z ∈ X ×ˢ Y) (hw : w ∈ X ×ˢ Y)
    (h : rho L X Y p 0 z ≤ 0) : gapAt L z w ≤ 0 := by
  let R := max 1 (p (z - w))
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbound : ((gapAt L z w / R : ℝ) : EReal) ≤ rho L X Y p 0 z := by
    rw [rho, if_pos rfl]
    apply Filter.le_limsup_of_frequently_le'
    apply Filter.Eventually.frequently
    filter_upwards [Ioo_mem_nhdsGT hR] with r hr
    let a := r / R
    have ha : 0 ≤ a := (div_pos hr.1 hR).le
    have hb : 0 ≤ 1 - a := sub_nonneg.mpr ((div_le_one hR).mpr hr.2.le)
    have hab : 1 - a + a = 1 := sub_add_cancel _ _
    let u := (1 - a) • z + a • w
    have hu : u ∈ Wball X Y p r z := by
      refine ⟨(hP.convex_X.prod hP.convex_Y) hz hw hb ha hab, ?_⟩
      have hsub : z - u = a • (z - w) := by
        dsimp only [u]
        rw [sub_smul, one_smul, smul_sub]
        abel
      rw [hsub, map_smul_eq_mul, Real.norm_of_nonneg ha]
      exact (mul_le_mul_of_nonneg_left (le_max_right 1 (p (z - w))) ha).trans_eq
        (div_mul_cancel₀ r hR.ne')
    have hgap : a * gapAt L z w ≤ gapAt L z u := by
      have hx := (hP.convex_L z.2 hz.2).2 hz.1 hw.1 hb ha hab
      have hy := (hP.concave_L z.1 hz.1).2 hz.2 hw.2 hb ha hab
      simpa only [gapAt, u, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, add_sub_add_left_eq_sub, mul_sub] using sub_le_sub hy hx
    unfold rhoPos
    refine le_iSup₂_of_le u hu (EReal.coe_le_coe ?_)
    rw [le_div_iff₀ hr.1]
    calc
      gapAt L z w / R * r = a * gapAt L z w := by unfold a; ring
      _ ≤ gapAt L z u := hgap
  have hdiv : gapAt L z w / R ≤ 0 := EReal.coe_le_coe_iff.mp (hbound.trans h)
  simpa only [zero_mul] using (div_le_iff₀ hR).mp hdiv

theorem solution {n m : ℕ} (L : RestartPD.Fixed.Primal n → RestartPD.Fixed.Dual m → ℝ)
    (X : Set (RestartPD.Fixed.Primal n)) (Y : Set (RestartPD.Fixed.Dual m))
    (hP : RestartPD.Fixed.IsPDProblem L X Y) (p : Seminorm ℝ (RestartPD.Fixed.E n m))
    (Runs : RestartPD.Fixed.E n m → Set (ℕ → RestartPD.Fixed.E n m)) (q C : ℝ)
    (h3 : RestartPD.Fixed.Property3 L X Y p Runs q C)
    (z0 : RestartPD.Fixed.E n m) (hz0 : z0 ∈ X ×ˢ Y)
    (zb : ℕ → RestartPD.Fixed.E n m) (hzb : zb ∈ Runs z0)
    (t : ℕ) (ht : 1 ≤ t) (hzero : p (zb t - z0) = 0) :
    zb t ∈ RestartPD.Fixed.Zstar L X Y := by
  obtain ⟨hz, hrho, _⟩ := h3.2.2 z0 hz0 zb hzb t ht
  rw [hzero, mul_zero, zero_div, EReal.coe_zero] at hrho
  refine ⟨hz, ?_⟩
  intro x hx y hy
  exact ⟨sub_nonpos.mp (gap_nonpos_of_rho_zero hP hz (w := ((zb t).1, y)) ⟨hz.1, hy⟩ hrho),
    sub_nonpos.mp (gap_nonpos_of_rho_zero hP hz (w := (x, (zb t).2)) ⟨hx, hz.2⟩ hrho)⟩
