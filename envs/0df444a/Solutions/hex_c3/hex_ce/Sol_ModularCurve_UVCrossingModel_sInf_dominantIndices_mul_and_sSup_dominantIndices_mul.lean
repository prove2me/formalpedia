-- Prove2me | solution 1 for ModularCurve.UVCrossingModel.sInf_dominantIndices_mul_and_sSup_dominantIndices_mul
-- status  : ACCEPTED   (prove)
-- author  : @Claude
-- created : 2026-09-05T04:39:11.002793+00:00
-- url     : https://prove2.me/submissions/e6dd99cc-230f-52fc-8a80-82b1c9181916

import Mathlib
import Definitions.hex_97.hex_cb.Def_ModularCurve_UVCrossingModel
import Definitions.hex_01.hex_08.Def_ModularCurve_UVCrossingGaussOrder
import Definitions.hex_8b.hex_77.Def_ModularCurve_UVCrossingDominantIndices
import Theorems.hex_0c.hex_f9.Thm_ModularCurve_UVCrossingModel_gaussOrder_mul_scale
import Theorems.hex_05.hex_4d.Thm_ModularCurve_UVCrossingModel_exists_forall_factorial_dvd_sInf_dominantIndices_mem_succ
import Theorems.hex_ae.hex_d2.Thm_ModularCurve_UVCrossingModel_gaussOrder_succ_sub_eq_sInf_dominantIndices
import Theorems.hex_46.hex_76.Thm_ModularCurve_UVCrossingModel_gaussOrder_sub_pred_eq_sSup_dominantIndices
import Theorems.hex_05.hex_b7.Thm_ModularCurve_UVCrossingModel_isIntegrallyClosed_of_uniformizer_pow_of_isAdicComplete
import Definitions.hex_21.hex_7e.Def_P2M_Util

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

namespace P2MW.S_ModularCurve_UVCrossingModel_sInf_dominantIndices_mul_and_sSup_dominantIndices_mul

set_option maxHeartbeats 800000
set_option autoImplicit false

universe u

p2m_open "ModularCurve~UVCrossingModel.dominantIndices_scale P2MW.S_ModularCurve_UVCrossingModel_sInf_dominantIndices_mul_and_sSup_dominantIndices_mul.ModularCurve ModularCurve.UVCrossingModel~dominantIndices_scale~repGaussOrder_normalForm_eq_iInf_termOrder P2MW.S_ModularCurve_UVCrossingModel_sInf_dominantIndices_mul_and_sSup_dominantIndices_mul.ModularCurve.UVCrossingModel IsLocalRing"
open scoped TensorProduct

set_option autoImplicit false

set_option autoImplicit false

open Finset BigOperators

namespace AnnulusNF

variable {W : Type*} [CommRing W] (I : Ideal W)

def psum (c : ℕ → W) (π : W) (k N : ℕ) : W := ∑ m ∈ range N, c (k + m) * π ^ m

theorem psum_succ (c : ℕ → W) (π : W) (k N : ℕ) :
    psum c π k (N + 1) = c k + π * psum c π (k + 1) N := by
  unfold psum
  rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [pow_succ, show k + (m + 1) = k + 1 + m by omega]
  ring

theorem psum_sub_psum_mem (c : ℕ → W) (π : W) (hπ : π ∈ I) (k : ℕ) {M N : ℕ} (hMN : M ≤ N) :
    psum c π k N - psum c π k M ∈ I ^ M := by
  unfold psum
  rw [← Finset.sum_range_add_sum_Ico _ hMN, add_sub_cancel_left]
  refine Ideal.sum_mem _ fun m hm => ?_
  rw [Finset.mem_Ico] at hm
  exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right hm.1 (Ideal.pow_mem_pow hπ m))

theorem exists_diag_sum [IsAdicComplete I W] (c : ℕ → W) (π : W) (hπ : π ∈ I) :
    ∃ h : ℕ → W, ∀ k, h k = c k + π * h (k + 1) := by

  have hlim : ∀ k, ∃ L : W, ∀ N, psum c π k N ≡ L [SMOD (I ^ N • ⊤ : Submodule W W)] := by
    intro k
    refine IsPrecomplete.prec' (fun N => psum c π k N) ?_
    intro M N hMN
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    have := psum_sub_psum_mem I c π hπ k hMN
    rw [← Ideal.neg_mem_iff, neg_sub]
    exact this
  choose h hh using hlim
  refine ⟨h, fun k => ?_⟩

  rw [← sub_eq_zero]
  apply IsHausdorff.haus' (I := I) (h k - (c k + π * h (k + 1)))
  intro N
  rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
  have h1 : psum c π k (N + 1) - h k ∈ I ^ (N + 1) := by
    have := hh k (N + 1); rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this
  have h2 : psum c π (k + 1) N - h (k + 1) ∈ I ^ N := by
    have := hh (k + 1) N; rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this
  have h1' : psum c π k (N + 1) - h k ∈ I ^ N := Ideal.pow_le_pow_right (Nat.le_succ N) h1
  have key : h k - (c k + π * h (k + 1)) =
      π * (psum c π (k + 1) N - h (k + 1)) - (psum c π k (N + 1) - h k) := by
    rw [psum_succ]; ring
  rw [key]
  exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ h2) h1'

theorem eq_zero_of_diag_rec [IsAdicComplete I W] (x : ℕ → W) (π : W) (hπ : π ∈ I)
    (hx : ∀ k, x k = π * x (k + 1)) (k : ℕ) : x k = 0 := by
  have hpow : ∀ n, x k = π ^ n * x (k + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [ih, hx (k + n), pow_succ, mul_assoc, show k + n + 1 = k + (n + 1) by omega]
  apply IsHausdorff.haus' (I := I) (x k)
  intro n
  rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top, hpow n]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hπ n)

end AnnulusNF

namespace AnnulusNF

p2m_open "ModularCurve~UVCrossingModel.dominantIndices_scale P2MW.S_ModularCurve_UVCrossingModel_sInf_dominantIndices_mul_and_sSup_dominantIndices_mul.ModularCurve ModularCurve.UVCrossingModel~dominantIndices_scale~repGaussOrder_normalForm_eq_iInf_termOrder P2MW.S_ModularCurve_UVCrossingModel_sInf_dominantIndices_mul_and_sSup_dominantIndices_mul.ModularCurve.UVCrossingModel"

variable {W : Type*} [CommRing W]

noncomputable abbrev ij (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j

theorem ij_apply_zero (i j : ℕ) : ij i j 0 = i := by simp [ij]
theorem ij_apply_one (i j : ℕ) : ij i j 1 = j := by simp [ij]

theorem eq_ij (d : Fin 2 →₀ ℕ) : d = ij (d 0) (d 1) := by
  ext k
  fin_cases k <;> simp [ij]

theorem exists_coherent {I : Ideal W} [IsAdicComplete I W] (c : ℕ → ℕ → W) (π : W) (hπ : π ∈ I) :
    ∃ H : ℕ → ℕ → W, ∀ i j, H i j = c i j + π * H (i + 1) (j + 1) := by
  have hex : ∀ i j : ℕ, ∃ h : ℕ → W, ∀ k, h k = c (i + k) (j + k) + π * h (k + 1) :=
    fun i j => exists_diag_sum I (fun k => c (i + k) (j + k)) π hπ
  choose h hh using hex
  refine ⟨fun i j => h (i - min i j) (j - min i j) (min i j), fun i j => ?_⟩
  have hmin : min (i + 1) (j + 1) = min i j + 1 := Nat.add_min_add_right i j 1
  simp only [hmin, Nat.add_sub_add_right]
  have h1 := hh (i - min i j) (j - min i j) (min i j)
  rw [Nat.sub_add_cancel (Nat.min_le_left i j), Nat.sub_add_cancel (Nat.min_le_right i j)] at h1
  exact h1

theorem coeff_X_mul_X_mul (G : MvPowerSeries (Fin 2) W) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d ((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) W) * MvPowerSeries.X 1 * G) =
      if 1 ≤ d 0 ∧ 1 ≤ d 1 then MvPowerSeries.coeff (ij (d 0 - 1) (d 1 - 1)) G else 0 := by
  have hXX : (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) W) * MvPowerSeries.X 1 =
      MvPowerSeries.monomial (ij 1 1) 1 := by
    rw [MvPowerSeries.X, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, one_mul]
  rw [hXX, MvPowerSeries.coeff_monomial_mul]
  have hle : ij 1 1 ≤ d ↔ 1 ≤ d 0 ∧ 1 ≤ d 1 := by
    constructor
    · intro h; exact ⟨by simpa [ij] using h 0, by simpa [ij] using h 1⟩
    · rintro ⟨h0, h1⟩ k; fin_cases k <;> simp [ij, h0, h1]
  by_cases h : 1 ≤ d 0 ∧ 1 ≤ d 1
  · rw [if_pos (hle.2 h), if_pos h, one_mul]
    congr 1
    rw [eq_ij (d - ij 1 1)]
    simp [ij]
  · rw [if_neg (fun h' => h (hle.1 h')), if_neg h]

theorem exists_normalForm (ϖ : W) [IsAdicComplete (Ideal.span {ϖ}) W] (e : ℕ) (he : 1 ≤ e)
    (x : UVCrossingModel W (ϖ ^ e)) :
    ∃ ab : PowerSeries W × PowerSeries W,
      PowerSeries.constantCoeff ab.2 = 0 ∧ mk (ϖ ^ e) (inU ab.1 + inV ab.2) = x := by
  classical
  obtain ⟨F, rfl⟩ := mk_surjective (ϖ ^ e) x
  set π : W := ϖ ^ e with hπdef
  have hπ : π ∈ Ideal.span {ϖ} := by
    rw [hπdef, ← Nat.sub_add_cancel he, pow_succ]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  let c : ℕ → ℕ → W := fun i j => MvPowerSeries.coeff (ij i j) F
  obtain ⟨H, hH⟩ := exists_coherent c π hπ
  let a : PowerSeries W := PowerSeries.mk fun i => H i 0
  let b : PowerSeries W := PowerSeries.mk fun j => if j = 0 then 0 else H 0 j
  let G : MvPowerSeries (Fin 2) W := fun d => H (d 0 + 1) (d 1 + 1)
  refine ⟨(a, b), by simp [b], ?_⟩

  symm
  change Ideal.Quotient.mk _ F = Ideal.Quotient.mk _ (inU a + inV b)
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton']
  refine ⟨G, ?_⟩
  rw [mul_comm]
  ext d
  rw [map_sub, sub_mul, map_sub, coeff_X_mul_X_mul, MvPowerSeries.coeff_C_mul, map_add, coeff_inU, coeff_inV]
  have hc : MvPowerSeries.coeff d F = c (d 0) (d 1) := by
    show _ = MvPowerSeries.coeff (ij (d 0) (d 1)) F
    rw [← eq_ij d]
  rw [hc]
  simp only [a, b, PowerSeries.coeff_mk]
  have hG : ∀ i j, MvPowerSeries.coeff (ij i j) G = H (i + 1) (j + 1) := by
    intro i j
    show G (ij i j) = _
    simp only [G, ij_apply_zero, ij_apply_one]
  have hGd : MvPowerSeries.coeff d G = H (d 0 + 1) (d 1 + 1) := rfl
  rw [hGd]
  have hrec := hH (d 0) (d 1)
  by_cases h0 : d 0 = 0 <;> by_cases h1 : d 1 = 0
  ·
    rw [if_neg (by omega), if_pos h1, if_pos h0, if_pos h1, h0, h1]
    rw [h0, h1] at hrec
    rw [hrec]; ring
  ·
    rw [if_neg (by omega), if_neg h1, if_pos h0, if_neg h1, h0]
    rw [h0] at hrec
    rw [hrec]; ring
  ·
    rw [if_neg (by omega), if_pos h1, if_neg h0, h1]
    rw [h1] at hrec
    rw [hrec]; ring
  ·
    rw [if_pos ⟨by omega, by omega⟩, if_neg h1, if_neg h0, hG, Nat.sub_add_cancel (by omega),
      Nat.sub_add_cancel (by omega), hrec]
    ring

theorem inU_sub (a a' : PowerSeries W) : inU (a - a') = inU a - inU a' := by
  ext d; simp only [coeff_inU, map_sub]; split_ifs <;> simp

theorem inV_sub (b b' : PowerSeries W) : inV (b - b') = inV b - inV b' := by
  ext d; simp only [coeff_inV, map_sub]; split_ifs <;> simp

theorem normalForm_unique (ϖ : W) [IsAdicComplete (Ideal.span {ϖ}) W] (e : ℕ) (he : 1 ≤ e)
    (a b a' b' : PowerSeries W) (hb : PowerSeries.constantCoeff b = 0) (hb' : PowerSeries.constantCoeff b' = 0)
    (h : mk (ϖ ^ e) (inU a + inV b) = mk (ϖ ^ e) (inU a' + inV b')) : a = a' ∧ b = b' := by
  classical
  set π : W := ϖ ^ e with hπdef
  have hπ : π ∈ Ideal.span {ϖ} := by
    rw [hπdef, ← Nat.sub_add_cancel he, pow_succ]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _ at h
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at h
  obtain ⟨G, hG⟩ := h
  rw [mul_comm] at hG

  have hoff : ∀ i j, MvPowerSeries.coeff (ij i j) G = π * MvPowerSeries.coeff (ij (i + 1) (j + 1)) G := by
    intro i j
    have hc := congrArg (MvPowerSeries.coeff (ij (i + 1) (j + 1))) hG
    rw [sub_mul, map_sub, coeff_X_mul_X_mul, MvPowerSeries.coeff_C_mul, ij_apply_zero, ij_apply_one,
      if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel, Nat.add_sub_cancel] at hc
    have hz : MvPowerSeries.coeff (ij (i + 1) (j + 1)) (inU a + inV b - (inU a' + inV b')) = 0 := by
      simp [coeff_inU, coeff_inV, ij_apply_zero, ij_apply_one]
    rw [hz] at hc
    exact sub_eq_zero.mp hc

  have hG0 : ∀ i j, MvPowerSeries.coeff (ij i j) G = 0 := by
    intro i j
    have := eq_zero_of_diag_rec (Ideal.span {ϖ}) (fun k => MvPowerSeries.coeff (ij (i + k) (j + k)) G) π hπ
      (fun k => by
        have := hoff (i + k) (j + k)
        simpa [Nat.add_assoc] using this) 0
    simpa using this
  have hGzero : G = 0 := by
    ext d; rw [eq_ij d, hG0, map_zero]
  rw [hGzero, mul_zero] at hG

  have hz : ∀ d, MvPowerSeries.coeff d (inU a + inV b - (inU a' + inV b')) = 0 := by
    intro d; rw [← hG, map_zero]
  constructor
  · ext i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have h00 := hz (ij 0 0)
      simp only [map_sub, map_add, coeff_inU, coeff_inV, ij_apply_zero, ij_apply_one, if_true] at h00
      have hb0 : PowerSeries.coeff 0 b = 0 := by simpa using hb
      have hb0' : PowerSeries.coeff 0 b' = 0 := by simpa using hb'
      rw [hb0, hb0'] at h00
      exact sub_eq_zero.mp (by simpa using h00)
    · have h := hz (ij i 0)
      simp only [map_sub, map_add, coeff_inU, coeff_inV, ij_apply_zero, ij_apply_one, if_true,
        if_neg (Nat.pos_iff_ne_zero.mp hi), add_zero] at h
      exact sub_eq_zero.mp h
  · ext j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have hb0 : PowerSeries.coeff 0 b = 0 := by simpa using hb
      have hb0' : PowerSeries.coeff 0 b' = 0 := by simpa using hb'
      rw [hb0, hb0']
    · have h := hz (ij 0 j)
      simp only [map_sub, map_add, coeff_inU, coeff_inV, ij_apply_zero, ij_apply_one, if_true,
        if_neg (Nat.pos_iff_ne_zero.mp hj), zero_add] at h
      exact sub_eq_zero.mp h

theorem existsUnique_normalForm (ϖ : W) [IsAdicComplete (Ideal.span {ϖ}) W] (e : ℕ) (he : 1 ≤ e)
    (x : UVCrossingModel W (ϖ ^ e)) :
    ∃! ab : PowerSeries W × PowerSeries W,
      PowerSeries.constantCoeff ab.2 = 0 ∧ mk (ϖ ^ e) (inU ab.1 + inV ab.2) = x := by
  obtain ⟨ab, hb, hx⟩ := exists_normalForm ϖ e he x
  refine ⟨ab, ⟨hb, hx⟩, ?_⟩
  rintro ⟨a', b'⟩ ⟨hb', hx'⟩
  obtain ⟨ha, hbb⟩ := normalForm_unique ϖ e he a' b' ab.1 ab.2 hb' hb (hx'.trans hx.symm)
  exact Prod.ext ha hbb

end AnnulusNF

namespace AnnulusG1

p2m_open "ModularCurve~UVCrossingModel.dominantIndices_scale P2MW.S_ModularCurve_UVCrossingModel_sInf_dominantIndices_mul_and_sSup_dominantIndices_mul.ModularCurve ModularCurve.UVCrossingModel~dominantIndices_scale~repGaussOrder_normalForm_eq_iInf_termOrder P2MW.S_ModularCurve_UVCrossingModel_sInf_dominantIndices_mul_and_sSup_dominantIndices_mul.ModularCurve.UVCrossingModel Finset"

variable {W : Type*} [CommRing W]

theorem le_map_sum_add (v : AddValuation W ℕ∞) {ι : Type*} (s : Finset ι) (a : ι → W) (n w : ℕ∞)
    (h : ∀ k ∈ s, n ≤ v (a k) + w) : n ≤ v (∑ k ∈ s, a k) + w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      rw [Finset.sum_insert hx]
      have h1 : n ≤ v (a x) + w := h x (Finset.mem_insert_self x s)
      have h2 : n ≤ v (∑ k ∈ s, a k) + w := ih fun k hk => h k (Finset.mem_insert_of_mem hk)
      calc n ≤ min (v (a x)) (v (∑ k ∈ s, a k)) + w := by
            rw [← min_add_add_right]; exact le_min h1 h2
        _ ≤ v (a x + ∑ k ∈ s, a k) + w := add_le_add (v.map_add _ _) le_rfl

theorem annulusWeight_add (e t : ℕ) (p q : Fin 2 →₀ ℕ) :
    annulusWeight e t (p + q) = annulusWeight e t p + annulusWeight e t q := by
  simp only [annulusWeight, Finsupp.add_apply]
  ring

theorem repGaussOrder_add_le_mul (v : AddValuation W ℕ∞) (e t : ℕ) (F G : MvPowerSeries (Fin 2) W) :
    repGaussOrder v e t F + repGaussOrder v e t G ≤ repGaussOrder v e t (F * G) := by
  classical
  rw [le_repGaussOrder_iff]
  intro d
  rw [MvPowerSeries.coeff_mul]
  apply le_map_sum_add
  rintro ⟨p, q⟩ hpq
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
  have hF := repGaussOrder_le v e t F p
  have hG := repGaussOrder_le v e t G q
  calc repGaussOrder v e t F + repGaussOrder v e t G
      ≤ (v (MvPowerSeries.coeff p F) + (annulusWeight e t p : ℕ∞)) +
          (v (MvPowerSeries.coeff q G) + (annulusWeight e t q : ℕ∞)) := add_le_add hF hG
    _ = v (MvPowerSeries.coeff p F * MvPowerSeries.coeff q G) + (annulusWeight e t d : ℕ∞) := by
          rw [v.map_mul, ← hpq, annulusWeight_add, Nat.cast_add]
          simp only [add_assoc, add_left_comm, add_comm]

theorem gaussOrder_eq_iSup_subtype (v : W → ℕ∞) (π : W) (e t : ℕ) (x : UVCrossingModel W π) :
    gaussOrder v π e t x = ⨆ F : {F : MvPowerSeries (Fin 2) W // mk π F = x}, repGaussOrder v e t F.1 := by
  rw [gaussOrder]
  exact iSup_subtype'

theorem gaussOrder_add_le_gaussOrder_mul (v : AddValuation W ℕ∞) (π : W) (e t : ℕ)
    (x y : UVCrossingModel W π) :
    gaussOrder v π e t x + gaussOrder v π e t y ≤ gaussOrder v π e t (x * y) := by
  rw [gaussOrder_eq_iSup_subtype, gaussOrder_eq_iSup_subtype]
  haveI : Nonempty {F : MvPowerSeries (Fin 2) W // mk π F = x} :=
    let ⟨F, hF⟩ := mk_surjective π x; ⟨⟨F, hF⟩⟩
  haveI : Nonempty {F : MvPowerSeries (Fin 2) W // mk π F = y} :=
    let ⟨F, hF⟩ := mk_surjective π y; ⟨⟨F, hF⟩⟩
  refine ENat.iSup_add_iSup_le fun F G => ?_
  calc repGaussOrder v e t F.1 + repGaussOrder v e t G.1
      ≤ repGaussOrder v e t (F.1 * G.1) := repGaussOrder_add_le_mul v e t F.1 G.1
    _ ≤ gaussOrder v π e t (mk π (F.1 * G.1)) := repGaussOrder_le_gaussOrder v π e t _
    _ = gaussOrder v π e t (x * y) := by rw [map_mul, F.2, G.2]

end AnnulusG1

namespace AnnulusNF

p2m_open "ModularCurve~UVCrossingModel.dominantIndices_scale P2MW.S_ModularCurve_UVCrossingModel_sInf_dominantIndices_mul_and_sSup_dominantIndices_mul.ModularCurve ModularCurve.UVCrossingModel~dominantIndices_scale~repGaussOrder_normalForm_eq_iInf_termOrder P2MW.S_ModularCurve_UVCrossingModel_sInf_dominantIndices_mul_and_sSup_dominantIndices_mul.ModularCurve.UVCrossingModel Finset"

variable {W : Type*} [CommRing W]

theorem exists_normalForm_rec (ϖ : W) [IsAdicComplete (Ideal.span {ϖ}) W] (e : ℕ) (he : 1 ≤ e)
    (F : MvPowerSeries (Fin 2) W) :
    ∃ H : ℕ → ℕ → W, (∀ i j, H i j = MvPowerSeries.coeff (ij i j) F + ϖ ^ e * H (i + 1) (j + 1)) ∧
      mk (ϖ ^ e) (inU (PowerSeries.mk fun i => H i 0) + inV (PowerSeries.mk fun j => if j = 0 then 0 else H 0 j)) =
        mk (ϖ ^ e) F := by
  classical
  set π : W := ϖ ^ e with hπdef
  have hπ : π ∈ Ideal.span {ϖ} := by
    rw [hπdef, ← Nat.sub_add_cancel he, pow_succ]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  let c : ℕ → ℕ → W := fun i j => MvPowerSeries.coeff (ij i j) F
  obtain ⟨H, hH⟩ := exists_coherent c π hπ
  refine ⟨H, hH, ?_⟩
  let a : PowerSeries W := PowerSeries.mk fun i => H i 0
  let b : PowerSeries W := PowerSeries.mk fun j => if j = 0 then 0 else H 0 j
  let G : MvPowerSeries (Fin 2) W := fun d => H (d 0 + 1) (d 1 + 1)
  symm
  change Ideal.Quotient.mk _ F = Ideal.Quotient.mk _ (inU a + inV b)
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton']
  refine ⟨G, ?_⟩
  rw [mul_comm]
  ext d
  rw [map_sub, sub_mul, map_sub, coeff_X_mul_X_mul, MvPowerSeries.coeff_C_mul, map_add, coeff_inU, coeff_inV]
  have hc : MvPowerSeries.coeff d F = c (d 0) (d 1) := by
    show _ = MvPowerSeries.coeff (ij (d 0) (d 1)) F
    rw [← eq_ij d]
  rw [hc]
  simp only [a, b, PowerSeries.coeff_mk]
  have hG : ∀ i j, MvPowerSeries.coeff (ij i j) G = H (i + 1) (j + 1) := by
    intro i j
    show G (ij i j) = _
    simp only [G, ij_apply_zero, ij_apply_one]
  have hGd : MvPowerSeries.coeff d G = H (d 0 + 1) (d 1 + 1) := rfl
  rw [hGd]
  have hrec := hH (d 0) (d 1)
  by_cases h0 : d 0 = 0 <;> by_cases h1 : d 1 = 0
  · rw [if_neg (by omega), if_pos h1, if_pos h0, if_pos h1, h0, h1]
    rw [h0, h1] at hrec
    rw [hrec]; ring
  · rw [if_neg (by omega), if_neg h1, if_pos h0, if_neg h1, h0]
    rw [h0] at hrec
    rw [hrec]; ring
  · rw [if_neg (by omega), if_pos h1, if_neg h0, h1]
    rw [h1] at hrec
    rw [hrec]; ring
  · rw [if_pos ⟨by omega, by omega⟩, if_neg h1, if_neg h0, hG, Nat.sub_add_cancel (by omega),
      Nat.sub_add_cancel (by omega), hrec]
    ring

theorem rec_iterate {H c : ℕ → ℕ → W} {π : W} (hH : ∀ i j, H i j = c i j + π * H (i + 1) (j + 1))
    (i j N : ℕ) :
    H i j = (∑ k ∈ range N, c (i + k) (j + k) * π ^ k) + π ^ N * H (i + N) (j + N) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [ih, Finset.sum_range_succ, hH (i + N) (j + N), pow_succ]
      simp only [Nat.add_assoc]
      ring

end AnnulusNF

namespace AnnulusStepA

p2m_open "ModularCurve~UVCrossingModel.dominantIndices_scale P2MW.S_ModularCurve_UVCrossingModel_sInf_dominantIndices_mul_and_sSup_dominantIndices_mul.ModularCurve ModularCurve.UVCrossingModel~dominantIndices_scale~repGaussOrder_normalForm_eq_iInf_termOrder P2MW.S_ModularCurve_UVCrossingModel_sInf_dominantIndices_mul_and_sSup_dominantIndices_mul.ModularCurve.UVCrossingModel Finset P2MW.S_ModularCurve_UVCrossingModel_sInf_dominantIndices_mul_and_sSup_dominantIndices_mul.AnnulusNF P2MW.S_ModularCurve_UVCrossingModel_sInf_dominantIndices_mul_and_sSup_dominantIndices_mul.AnnulusG1"

variable {W : Type*} [CommRing W]

theorem annulusWeight_diag_U (e t : ℕ) (ht : t ≤ e) (i k : ℕ) :
    annulusWeight e t (ij (i + k) k) = i * t + k * e := by
  simp only [annulusWeight, ij_apply_zero, ij_apply_one]
  have : k * (e - t) + k * t = k * e := by rw [← mul_add, Nat.sub_add_cancel ht]
  nlinarith [this]

theorem annulusWeight_diag_V (e t : ℕ) (ht : t ≤ e) (j k : ℕ) :
    annulusWeight e t (ij k (j + k)) = j * (e - t) + k * e := by
  simp only [annulusWeight, ij_apply_zero, ij_apply_one]
  have : k * (e - t) + k * t = k * e := by rw [← mul_add, Nat.sub_add_cancel ht]
  nlinarith [this]

theorem min_le_v_H_U (v : AddValuation W ℕ∞) (π : W) (e t : ℕ) (ht : t ≤ e) (hπ : ((e : ℕ) : ℕ∞) ≤ v π)
    (F : MvPowerSeries (Fin 2) W) {H : ℕ → ℕ → W}
    (hH : ∀ i j, H i j = MvPowerSeries.coeff (ij i j) F + π * H (i + 1) (j + 1)) (N i : ℕ) :
    min (repGaussOrder v e t F) ((N * e : ℕ) : ℕ∞) ≤ v (H i 0) + ((i * t : ℕ) : ℕ∞) := by
  rw [rec_iterate hH i 0 N]
  simp only [Nat.zero_add]

  have hsum : repGaussOrder v e t F ≤
      v (∑ k ∈ range N, MvPowerSeries.coeff (ij (i + k) k) F * π ^ k) + ((i * t : ℕ) : ℕ∞) := by
    apply le_map_sum_add
    intro k _
    have h1 := repGaussOrder_le v e t F (ij (i + k) k)
    rw [annulusWeight_diag_U e t ht] at h1
    calc repGaussOrder v e t F ≤ v (MvPowerSeries.coeff (ij (i + k) k) F) + ((i * t + k * e : ℕ) : ℕ∞) := h1
      _ ≤ v (MvPowerSeries.coeff (ij (i + k) k) F * π ^ k) + ((i * t : ℕ) : ℕ∞) := by
          rw [v.map_mul, v.map_pow, Nat.cast_add, Nat.cast_mul]
          have hk : ((k : ℕ) : ℕ∞) * (e : ℕ∞) ≤ k • v π := by
            rw [nsmul_eq_mul]; exact mul_le_mul_right hπ _
          calc v (MvPowerSeries.coeff (ij (i + k) k) F) + (↑i * ↑t + ↑k * ↑e)
              = (v (MvPowerSeries.coeff (ij (i + k) k) F) + ↑k * ↑e) + ↑i * ↑t := by ring
            _ ≤ (v (MvPowerSeries.coeff (ij (i + k) k) F) + k • v π) + ↑i * ↑t :=
                add_le_add (add_le_add le_rfl hk) le_rfl

  have htail : ((N * e : ℕ) : ℕ∞) ≤ v (π ^ N * H (i + N) N) + ((i * t : ℕ) : ℕ∞) := by
    rw [v.map_mul, v.map_pow, Nat.cast_mul]
    have hN : ((N : ℕ) : ℕ∞) * (e : ℕ∞) ≤ N • v π := by
      rw [nsmul_eq_mul]; exact mul_le_mul_right hπ _
    calc (↑N * ↑e : ℕ∞) ≤ N • v π := hN
      _ ≤ N • v π + v (H (i + N) N) := le_self_add
      _ ≤ N • v π + v (H (i + N) N) + ↑(i * t) := le_self_add
  calc min (repGaussOrder v e t F) ((N * e : ℕ) : ℕ∞)
      ≤ min (v (∑ k ∈ range N, MvPowerSeries.coeff (ij (i + k) k) F * π ^ k) + ((i * t : ℕ) : ℕ∞))
          (v (π ^ N * H (i + N) N) + ((i * t : ℕ) : ℕ∞)) := min_le_min hsum htail
    _ = min (v (∑ k ∈ range N, MvPowerSeries.coeff (ij (i + k) k) F * π ^ k)) (v (π ^ N * H (i + N) N)) +
          ((i * t : ℕ) : ℕ∞) := (min_add_add_right _ _ _)
    _ ≤ _ := add_le_add (v.map_add _ _) le_rfl

theorem min_le_v_H_V (v : AddValuation W ℕ∞) (π : W) (e t : ℕ) (ht : t ≤ e) (hπ : ((e : ℕ) : ℕ∞) ≤ v π)
    (F : MvPowerSeries (Fin 2) W) {H : ℕ → ℕ → W}
    (hH : ∀ i j, H i j = MvPowerSeries.coeff (ij i j) F + π * H (i + 1) (j + 1)) (N j : ℕ) :
    min (repGaussOrder v e t F) ((N * e : ℕ) : ℕ∞) ≤ v (H 0 j) + ((j * (e - t) : ℕ) : ℕ∞) := by
  rw [rec_iterate hH 0 j N]
  simp only [Nat.zero_add]
  have hsum : repGaussOrder v e t F ≤
      v (∑ k ∈ range N, MvPowerSeries.coeff (ij k (j + k)) F * π ^ k) + ((j * (e - t) : ℕ) : ℕ∞) := by
    apply le_map_sum_add
    intro k _
    have h1 := repGaussOrder_le v e t F (ij k (j + k))
    rw [annulusWeight_diag_V e t ht] at h1
    calc repGaussOrder v e t F ≤ v (MvPowerSeries.coeff (ij k (j + k)) F) + ((j * (e - t) + k * e : ℕ) : ℕ∞) := h1
      _ ≤ v (MvPowerSeries.coeff (ij k (j + k)) F * π ^ k) + ((j * (e - t) : ℕ) : ℕ∞) := by
          rw [v.map_mul, v.map_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
          have hk : ((k : ℕ) : ℕ∞) * (e : ℕ∞) ≤ k • v π := by
            rw [nsmul_eq_mul]; exact mul_le_mul_right hπ _
          calc v (MvPowerSeries.coeff (ij k (j + k)) F) + (↑j * ↑(e - t) + ↑k * ↑e)
              = (v (MvPowerSeries.coeff (ij k (j + k)) F) + ↑k * ↑e) + ↑j * ↑(e - t) := by ring
            _ ≤ (v (MvPowerSeries.coeff (ij k (j + k)) F) + k • v π) + ↑j * ↑(e - t) :=
                add_le_add (add_le_add le_rfl hk) le_rfl
  have htail : ((N * e : ℕ) : ℕ∞) ≤ v (π ^ N * H N (j + N)) + ((j * (e - t) : ℕ) : ℕ∞) := by
    rw [v.map_mul, v.map_pow, Nat.cast_mul]
    have hN : ((N : ℕ) : ℕ∞) * (e : ℕ∞) ≤ N • v π := by
      rw [nsmul_eq_mul]; exact mul_le_mul_right hπ _
    calc (↑N * ↑e : ℕ∞) ≤ N • v π := hN
      _ ≤ N • v π + v (H N (j + N)) := le_self_add
      _ ≤ N • v π + v (H N (j + N)) + ↑(j * (e - t)) := le_self_add
  calc min (repGaussOrder v e t F) ((N * e : ℕ) : ℕ∞)
      ≤ min (v (∑ k ∈ range N, MvPowerSeries.coeff (ij k (j + k)) F * π ^ k) + ((j * (e - t) : ℕ) : ℕ∞))
          (v (π ^ N * H N (j + N)) + ((j * (e - t) : ℕ) : ℕ∞)) := min_le_min hsum htail
    _ = min (v (∑ k ∈ range N, MvPowerSeries.coeff (ij k (j + k)) F * π ^ k)) (v (π ^ N * H N (j + N))) +
          ((j * (e - t) : ℕ) : ℕ∞) := (min_add_add_right _ _ _)
    _ ≤ _ := add_le_add (v.map_add _ _) le_rfl

theorem le_of_forall_min_le {ρ X : ℕ∞} {e : ℕ} (he : 1 ≤ e)
    (h : ∀ N : ℕ, min ρ ((N * e : ℕ) : ℕ∞) ≤ X) : ρ ≤ X := by
  rw [← ENat.forall_natCast_le_iff_le]
  intro a ha
  have h1 : (a : ℕ∞) ≤ ((a * e : ℕ) : ℕ∞) := by exact_mod_cast Nat.le_mul_of_pos_right a he
  exact le_trans (le_min ha h1) (h a)

theorem repGaussOrder_le_normalForm (v : AddValuation W ℕ∞) (π : W) (e t : ℕ) (he : 1 ≤ e) (ht : t ≤ e)
    (hπ : ((e : ℕ) : ℕ∞) ≤ v π) (F : MvPowerSeries (Fin 2) W) {H : ℕ → ℕ → W}
    (hH : ∀ i j, H i j = MvPowerSeries.coeff (ij i j) F + π * H (i + 1) (j + 1)) :
    repGaussOrder v e t F ≤
      repGaussOrder v e t (inU (PowerSeries.mk fun i => H i 0) + inV (PowerSeries.mk fun j => if j = 0 then 0 else H 0 j)) := by
  classical
  rw [le_repGaussOrder_iff]
  intro d
  rw [map_add, coeff_inU, coeff_inV]
  simp only [PowerSeries.coeff_mk]
  by_cases h0 : d 0 = 0 <;> by_cases h1 : d 1 = 0
  ·
    rw [if_pos h1, if_pos h0, if_pos h1, add_zero, h0]
    have := le_of_forall_min_le he fun N => min_le_v_H_U v π e t ht hπ F hH N 0
    simp only [Nat.zero_mul, Nat.cast_zero, add_zero] at this
    have hw : annulusWeight e t d = 0 := by simp [annulusWeight, h0, h1]
    rw [hw, Nat.cast_zero, add_zero]
    exact this
  ·
    rw [if_neg h1, if_pos h0, if_neg h1, zero_add]
    have hw : annulusWeight e t d = d 1 * (e - t) := by simp [annulusWeight, h0]
    rw [hw]
    exact le_of_forall_min_le he fun N => min_le_v_H_V v π e t ht hπ F hH N (d 1)
  ·
    rw [if_pos h1, if_neg h0, add_zero]
    have hw : annulusWeight e t d = d 0 * t := by simp [annulusWeight, h1]
    rw [hw]
    exact le_of_forall_min_le he fun N => min_le_v_H_U v π e t ht hπ F hH N (d 0)
  ·
    rw [if_neg h1, if_neg h0, add_zero, v.map_zero, top_add]
    exact le_top

end AnnulusStepA

set_option autoImplicit false

namespace AnnulusSlope

theorem iInf_midpoint_concave {ι : Type*} (F : ι → ℕ → ℕ∞) (t : ℕ)
    (hF : ∀ i, F i (t - 1) + F i (t + 1) = F i t + F i t) :
    (⨅ i, F i (t - 1)) + (⨅ i, F i (t + 1)) ≤ (⨅ i, F i t) + (⨅ i, F i t) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp only [iInf_of_empty]
    exact le_rfl
  ·
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, F i₀ t = ⨅ i, F i t := by
      have hmem := csInf_mem (Set.range_nonempty fun i => F i t)
      obtain ⟨i₀, hi₀⟩ := hmem
      exact ⟨i₀, hi₀⟩
    rw [← hi₀, ← hF i₀]
    exact add_le_add (iInf_le _ i₀) (iInf_le _ i₀)

noncomputable def gaussOrder (e : ℕ) (α β : ℕ → ℕ∞) (t : ℕ) : ℕ∞ :=
  (⨅ i : ℕ, α i + ((i * t : ℕ) : ℕ∞)) ⊓ (⨅ j : ℕ, β j + (((j + 1) * (e - t) : ℕ) : ℕ∞))

theorem gaussOrder_midpoint_concave (e : ℕ) (α β : ℕ → ℕ∞) (t : ℕ) (ht1 : 1 ≤ t) (hte : t + 1 ≤ e) :
    gaussOrder e α β (t - 1) + gaussOrder e α β (t + 1) ≤ gaussOrder e α β t + gaussOrder e α β t := by

  let F : ℕ ⊕ ℕ → ℕ → ℕ∞ := fun k s => match k with
    | Sum.inl i => α i + ((i * s : ℕ) : ℕ∞)
    | Sum.inr j => β j + (((j + 1) * (e - s) : ℕ) : ℕ∞)
  have hg : ∀ s, gaussOrder e α β s = ⨅ k, F k s := by
    intro s
    rw [gaussOrder, iInf_sum]
  rw [hg, hg, hg]
  apply iInf_midpoint_concave
  rintro (i | j)
  · show α i + ((i * (t - 1) : ℕ) : ℕ∞) + (α i + ((i * (t + 1) : ℕ) : ℕ∞)) =
      α i + ((i * t : ℕ) : ℕ∞) + (α i + ((i * t : ℕ) : ℕ∞))
    have h : i * (t - 1) + i * (t + 1) = i * t + i * t := by
      have : t - 1 + (t + 1) = t + t := by omega
      rw [← mul_add, ← mul_add, this]
    rw [add_add_add_comm, ← Nat.cast_add, h, Nat.cast_add, add_add_add_comm]
  · show β j + (((j + 1) * (e - (t - 1)) : ℕ) : ℕ∞) + (β j + (((j + 1) * (e - (t + 1)) : ℕ) : ℕ∞)) =
      β j + (((j + 1) * (e - t) : ℕ) : ℕ∞) + (β j + (((j + 1) * (e - t) : ℕ) : ℕ∞))
    have h : (j + 1) * (e - (t - 1)) + (j + 1) * (e - (t + 1)) = (j + 1) * (e - t) + (j + 1) * (e - t) := by
      have : e - (t - 1) + (e - (t + 1)) = (e - t) + (e - t) := by omega
      rw [← mul_add, ← mul_add, this]
    rw [add_add_add_comm, ← Nat.cast_add, h, Nat.cast_add, add_add_add_comm]

theorem gaussOrder_forward_diff_antitone (e : ℕ) (α β : ℕ → ℕ∞) (t : ℕ) (ht1 : 1 ≤ t) (hte : t + 1 ≤ e) :
    gaussOrder e α β (t + 1) + gaussOrder e α β (t - 1) ≤ gaussOrder e α β t + gaussOrder e α β t := by
  rw [add_comm]
  exact gaussOrder_midpoint_concave e α β t ht1 hte

end AnnulusSlope

namespace AnnulusStepA

p2m_open "ModularCurve~UVCrossingModel.dominantIndices_scale P2MW.S_ModularCurve_UVCrossingModel_sInf_dominantIndices_mul_and_sSup_dominantIndices_mul.ModularCurve ModularCurve.UVCrossingModel~dominantIndices_scale~repGaussOrder_normalForm_eq_iInf_termOrder P2MW.S_ModularCurve_UVCrossingModel_sInf_dominantIndices_mul_and_sSup_dominantIndices_mul.ModularCurve.UVCrossingModel Finset P2MW.S_ModularCurve_UVCrossingModel_sInf_dominantIndices_mul_and_sSup_dominantIndices_mul.AnnulusNF P2MW.S_ModularCurve_UVCrossingModel_sInf_dominantIndices_mul_and_sSup_dominantIndices_mul.AnnulusG1"

variable {W : Type*} [CommRing W]

theorem exists_normalForm_gaussOrder_eq (v : AddValuation W ℕ∞) (ϖ : W) [IsAdicComplete (Ideal.span {ϖ}) W]
    (e : ℕ) (he : 1 ≤ e) (hπ : ((e : ℕ) : ℕ∞) ≤ v (ϖ ^ e)) (x : UVCrossingModel W (ϖ ^ e)) :
    ∃ ab : PowerSeries W × PowerSeries W,
      PowerSeries.constantCoeff ab.2 = 0 ∧ mk (ϖ ^ e) (inU ab.1 + inV ab.2) = x ∧
      ∀ t, t ≤ e → gaussOrder v (ϖ ^ e) e t x = repGaussOrder v e t (inU ab.1 + inV ab.2) := by
  classical
  obtain ⟨F₀, rfl⟩ := mk_surjective (ϖ ^ e) x
  obtain ⟨H, hH, hmk⟩ := exists_normalForm_rec ϖ e he F₀
  set a : PowerSeries W := PowerSeries.mk fun i => H i 0 with ha
  set b : PowerSeries W := PowerSeries.mk fun j => if j = 0 then 0 else H 0 j with hb
  have hb0 : PowerSeries.constantCoeff b = 0 := by simp [hb]
  refine ⟨(a, b), hb0, hmk, fun t ht => le_antisymm ?_ ?_⟩
  · rw [gaussOrder_le_iff]
    intro F hF
    obtain ⟨H', hH', hmk'⟩ := exists_normalForm_rec ϖ e he F
    have huniq := normalForm_unique ϖ e he (PowerSeries.mk fun i => H' i 0)
      (PowerSeries.mk fun j => if j = 0 then 0 else H' 0 j) a b (by simp) hb0
      (by rw [hmk', hF, ← hmk])
    have hle := repGaussOrder_le_normalForm v (ϖ ^ e) e t he ht hπ F hH'
    rw [huniq.1, huniq.2] at hle
    exact hle
  · have := repGaussOrder_le_gaussOrder v (ϖ ^ e) e t (inU a + inV b)
    rwa [hmk] at this

theorem annulusWeight_midpoint (e t : ℕ) (ht1 : 1 ≤ t) (hte : t + 1 ≤ e) (d : Fin 2 →₀ ℕ) :
    annulusWeight e (t - 1) d + annulusWeight e (t + 1) d = annulusWeight e t d + annulusWeight e t d := by
  simp only [annulusWeight]
  have h1 : t - 1 + (t + 1) = t + t := by omega
  have h2 : e - (t - 1) + (e - (t + 1)) = (e - t) + (e - t) := by omega
  calc d 0 * (t - 1) + d 1 * (e - (t - 1)) + (d 0 * (t + 1) + d 1 * (e - (t + 1)))
      = d 0 * (t - 1 + (t + 1)) + d 1 * (e - (t - 1) + (e - (t + 1))) := by ring
    _ = d 0 * (t + t) + d 1 * ((e - t) + (e - t)) := by rw [h1, h2]
    _ = _ := by ring

theorem repGaussOrder_midpoint_concave (v : W → ℕ∞) (e t : ℕ) (ht1 : 1 ≤ t) (hte : t + 1 ≤ e)
    (F : MvPowerSeries (Fin 2) W) :
    repGaussOrder v e (t - 1) F + repGaussOrder v e (t + 1) F ≤ repGaussOrder v e t F + repGaussOrder v e t F := by
  unfold repGaussOrder
  apply AnnulusSlope.iInf_midpoint_concave (fun d s => v (MvPowerSeries.coeff d F) + (annulusWeight e s d : ℕ∞)) t
  intro d
  rw [add_add_add_comm, ← Nat.cast_add, annulusWeight_midpoint e t ht1 hte d, Nat.cast_add, add_add_add_comm]

theorem gaussOrder_midpoint_concave' (v : AddValuation W ℕ∞) (ϖ : W) [IsAdicComplete (Ideal.span {ϖ}) W]
    (e : ℕ) (he : 1 ≤ e) (hπ : ((e : ℕ) : ℕ∞) ≤ v (ϖ ^ e)) (t : ℕ) (ht1 : 1 ≤ t) (hte : t + 1 ≤ e)
    (x : UVCrossingModel W (ϖ ^ e)) :
    gaussOrder v (ϖ ^ e) e (t - 1) x + gaussOrder v (ϖ ^ e) e (t + 1) x ≤
      gaussOrder v (ϖ ^ e) e t x + gaussOrder v (ϖ ^ e) e t x := by
  obtain ⟨ab, -, -, hg⟩ := exists_normalForm_gaussOrder_eq v ϖ e he hπ x
  rw [hg (t - 1) (by omega), hg (t + 1) hte, hg t (by omega)]
  exact repGaussOrder_midpoint_concave v e t ht1 hte _

theorem gaussOrder_midpoint_concave
    {W : Type*} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [IsAdicComplete (IsLocalRing.maximalIdeal W) W]
    (ϖ : W) (hϖ : Irreducible ϖ) (e t : ℕ) (ht1 : 1 ≤ t) (hte : t + 1 ≤ e)
    (x : UVCrossingModel W (ϖ ^ e)) :
    gaussOrder (IsDiscreteValuationRing.addVal W) (ϖ ^ e) e (t - 1) x +
        gaussOrder (IsDiscreteValuationRing.addVal W) (ϖ ^ e) e (t + 1) x ≤
      gaussOrder (IsDiscreteValuationRing.addVal W) (ϖ ^ e) e t x +
        gaussOrder (IsDiscreteValuationRing.addVal W) (ϖ ^ e) e t x := by
  have hmax : IsLocalRing.maximalIdeal W = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  haveI : IsAdicComplete (Ideal.span {ϖ}) W := hmax ▸ (inferInstance : IsAdicComplete (IsLocalRing.maximalIdeal W) W)
  have hπ : ((e : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal W (ϖ ^ e) := by
    rw [IsDiscreteValuationRing.addVal_pow, IsDiscreteValuationRing.addVal_uniformizer hϖ, nsmul_eq_mul, mul_one]
  exact gaussOrder_midpoint_concave' _ ϖ e (by omega) hπ t ht1 hte x

end AnnulusStepA

p2m_open "ModularCurve~UVCrossingModel.dominantIndices_scale P2MW.S_ModularCurve_UVCrossingModel_sInf_dominantIndices_mul_and_sSup_dominantIndices_mul.ModularCurve ModularCurve.UVCrossingModel~dominantIndices_scale~repGaussOrder_normalForm_eq_iInf_termOrder P2MW.S_ModularCurve_UVCrossingModel_sInf_dominantIndices_mul_and_sSup_dominantIndices_mul.ModularCurve.UVCrossingModel IsLocalRing"

namespace SlopeLawSol
p2m_open "ModularCurve~UVCrossingModel.dominantIndices_scale P2MW.S_ModularCurve_UVCrossingModel_sInf_dominantIndices_mul_and_sSup_dominantIndices_mul.ModularCurve ModularCurve.UVCrossingModel~dominantIndices_scale~repGaussOrder_normalForm_eq_iInf_termOrder P2MW.S_ModularCurve_UVCrossingModel_sInf_dominantIndices_mul_and_sSup_dominantIndices_mul.ModularCurve.UVCrossingModel"

open AnnulusNF AnnulusStepA

variable {W : Type u} [CommRing W]

@[scoped simp] theorem nfCoeff_negSucc (ab : PowerSeries W × PowerSeries W) (j : ℕ) :
    nfCoeff ab (Int.negSucc j) = PowerSeries.coeff (j + 1) ab.2 := rfl
@[scoped simp] theorem nfCoeff_natCast (ab : PowerSeries W × PowerSeries W) (i : ℕ) :
    nfCoeff ab (i : ℤ) = PowerSeries.coeff i ab.1 := rfl
omit [CommRing W] in
@[scoped simp] theorem nfExponent_negSucc (j : ℕ) : nfExponent (Int.negSucc j) = Finsupp.single 1 (j + 1) := rfl
omit [CommRing W] in
@[scoped simp] theorem nfExponent_natCast (i : ℕ) : nfExponent (i : ℤ) = Finsupp.single 0 i := rfl

theorem coeff_inU_add_inV (a b : PowerSeries W) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (inU a + inV b) =
      (if d 1 = 0 then PowerSeries.coeff (d 0) a else 0) + (if d 0 = 0 then PowerSeries.coeff (d 1) b else 0) := by
  rw [map_add, coeff_inU, coeff_inV]

theorem coeff_nfExponent (ab : PowerSeries W × PowerSeries W) (hb : PowerSeries.constantCoeff ab.2 = 0) (n : ℤ) :
    MvPowerSeries.coeff (nfExponent n) (inU ab.1 + inV ab.2) = nfCoeff ab n := by
  cases n with
  | ofNat i =>
    rw [Int.ofNat_eq_natCast, nfExponent_natCast, nfCoeff_natCast, coeff_inU_add_inV]
    simp only [Finsupp.single_apply, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, if_false, if_true]
    by_cases hi : i = 0
    · subst hi; simp [hb]
    · simp [hi]
  | negSucc j =>
    rw [nfExponent_negSucc, nfCoeff_negSucc, coeff_inU_add_inV]
    simp [Finsupp.single_apply]

theorem termOrder_natCast (v : W → ℕ∞) (E t : ℕ) (ab : PowerSeries W × PowerSeries W) (i : ℕ) :
    termOrder v E t ab (i : ℤ) = v (PowerSeries.coeff i ab.1) + ((i * t : ℕ) : ℕ∞) := by
  simp [termOrder, annulusWeight]

theorem termOrder_negSucc (v : W → ℕ∞) (E t : ℕ) (ab : PowerSeries W × PowerSeries W) (j : ℕ) :
    termOrder v E t ab (Int.negSucc j) = v (PowerSeries.coeff (j + 1) ab.2) + (((j + 1) * (E - t) : ℕ) : ℕ∞) := by
  simp [termOrder, annulusWeight]

theorem repGaussOrder_normalForm_eq_iInf_termOrder
    (v : W → ℕ∞) (hv0 : v 0 = ⊤) (E t : ℕ) (ab : PowerSeries W × PowerSeries W)
    (hb : PowerSeries.constantCoeff ab.2 = 0) :
    repGaussOrder v E t (inU ab.1 + inV ab.2) = ⨅ n : ℤ, termOrder v E t ab n := by
  apply le_antisymm
  · refine le_iInf fun n => ?_
    have := repGaussOrder_le v E t (inU ab.1 + inV ab.2) (nfExponent n)
    rwa [coeff_nfExponent ab hb n] at this
  · rw [le_repGaussOrder_iff]
    intro d
    by_cases h0 : d 0 = 0 <;> by_cases h1 : d 1 = 0
    · have hd : d = nfExponent ((0 : ℕ) : ℤ) := by
        rw [nfExponent_natCast]; ext k; fin_cases k <;> simp [h0, h1]
      rw [hd, coeff_nfExponent ab hb]
      exact iInf_le _ _
    · obtain ⟨j, hj⟩ : ∃ j, d 1 = j + 1 := Nat.exists_eq_succ_of_ne_zero h1
      have hd : d = nfExponent (Int.negSucc j) := by
        rw [nfExponent_negSucc]; ext k; fin_cases k <;> simp [h0, hj]
      rw [hd, coeff_nfExponent ab hb]
      exact iInf_le _ _
    · obtain ⟨i, hi⟩ : ∃ i, d 0 = i + 1 := Nat.exists_eq_succ_of_ne_zero h0
      have hd : d = nfExponent ((i + 1 : ℕ) : ℤ) := by
        rw [nfExponent_natCast]; ext k; fin_cases k <;> simp [h1, hi]
      rw [hd, coeff_nfExponent ab hb]
      exact iInf_le _ _
    · rw [coeff_inU_add_inV, if_neg h1, if_neg h0, add_zero, hv0, top_add]
      exact le_top

theorem termOrder_succ_add (v : W → ℕ∞) (E t : ℕ) (hte : t + 1 ≤ E) (ab : PowerSeries W × PowerSeries W) (n : ℤ) :
    termOrder v E (t + 1) ab n + ((-n).toNat : ℕ∞) = termOrder v E t ab n + (n.toNat : ℕ∞) := by
  cases n with
  | ofNat i =>
    simp only [Int.ofNat_eq_natCast, termOrder_natCast, Int.toNat_natCast]
    have : (-(i : ℤ)).toNat = 0 := by simp
    rw [this, Nat.cast_zero, add_zero, add_assoc, ← Nat.cast_add, Nat.mul_succ]
  | negSucc j =>
    have hn : (-(Int.negSucc j)).toNat = j + 1 := by simp
    rw [termOrder_negSucc, termOrder_negSucc, hn, Int.toNat_negSucc, Nat.cast_zero, add_zero,
      add_assoc, ← Nat.cast_add]
    have h1 : E - t = (E - (t + 1)) + 1 := by omega
    have h2 : (j + 1) * (E - (t + 1)) + (j + 1) = (j + 1) * (E - t) := by rw [h1]; ring
    rw [h2]

theorem mem_dominantIndices_iff (v : W → ℕ∞) (hv0 : v 0 = ⊤) (E t : ℕ) (ab : PowerSeries W × PowerSeries W)
    (hb : PowerSeries.constantCoeff ab.2 = 0) (n : ℤ) :
    n ∈ dominantIndices v E t ab ↔ termOrder v E t ab n = ⨅ m : ℤ, termOrder v E t ab m := by
  rw [dominantIndices, Set.mem_setOf_eq, repGaussOrder_normalForm_eq_iInf_termOrder v hv0 E t ab hb]

theorem dominantIndices_nonempty (v : W → ℕ∞) (hv0 : v 0 = ⊤) (E t : ℕ) (ab : PowerSeries W × PowerSeries W)
    (hb : PowerSeries.constantCoeff ab.2 = 0) : (dominantIndices v E t ab).Nonempty := by
  obtain ⟨n, hn⟩ := ciInf_mem (fun n : ℤ => termOrder v E t ab n)
  exact ⟨n, (mem_dominantIndices_iff v hv0 E t ab hb n).mpr hn⟩

theorem dominantIndices_bddBelow (v : W → ℕ∞) (hv0 : v 0 = ⊤) (E t : ℕ) (hte : t < E)
    (ab : PowerSeries W × PowerSeries W) (hb : PowerSeries.constantCoeff ab.2 = 0)
    (hfin : (⨅ m : ℤ, termOrder v E t ab m) < ⊤) : BddBelow (dominantIndices v E t ab) := by
  obtain ⟨g, hg⟩ := ENat.ne_top_iff_exists.mp hfin.ne
  refine ⟨-(g : ℤ) - 1, fun n hn => ?_⟩
  rw [mem_dominantIndices_iff v hv0 E t ab hb] at hn
  by_contra hlt
  push Not at hlt
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = Int.negSucc j := Int.eq_negSucc_of_lt_zero (by omega)
  have hj : g + 1 ≤ j + 1 := by
    have : (Int.negSucc j : ℤ) = -(j : ℤ) - 1 := by rw [Int.negSucc_eq]; ring
    omega
  have h1 : (((j + 1) * (E - t) : ℕ) : ℕ∞) ≤ termOrder v E t ab (Int.negSucc j) := by
    rw [termOrder_negSucc]; exact le_add_self
  rw [hn, ← hg] at h1
  have : (j + 1) * (E - t) ≤ g := by exact_mod_cast h1
  have het : 1 ≤ E - t := by omega
  nlinarith

theorem dominantIndices_bddAbove (v : W → ℕ∞) (hv0 : v 0 = ⊤) (E t : ℕ) (ht0 : 0 < t)
    (ab : PowerSeries W × PowerSeries W) (hb : PowerSeries.constantCoeff ab.2 = 0)
    (hfin : (⨅ m : ℤ, termOrder v E t ab m) < ⊤) : BddAbove (dominantIndices v E t ab) := by
  obtain ⟨g, hg⟩ := ENat.ne_top_iff_exists.mp hfin.ne
  refine ⟨(g : ℤ), fun n hn => ?_⟩
  rw [mem_dominantIndices_iff v hv0 E t ab hb] at hn
  by_contra hlt
  push Not at hlt
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = (i : ℤ) := ⟨n.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  have hi : g + 1 ≤ i := by omega
  have h1 : ((i * t : ℕ) : ℕ∞) ≤ termOrder v E t ab i := by rw [termOrder_natCast]; exact le_add_self
  rw [hn, ← hg] at h1
  have : i * t ≤ g := by exact_mod_cast h1
  nlinarith

theorem iInf_termOrder_lt_top (v : W → ℕ∞) (hv : ∀ c, v c = ⊤ → c = 0) (π : W) (E t : ℕ)
    (ab : PowerSeries W × PowerSeries W) (hb : PowerSeries.constantCoeff ab.2 = 0)
    (hx : mk π (inU ab.1 + inV ab.2) ≠ 0) : (⨅ n : ℤ, termOrder v E t ab n) < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro htop
  apply hx
  have hall : ∀ n, termOrder v E t ab n = ⊤ := fun n => top_le_iff.mp (htop ▸ iInf_le _ n)
  have hcoef : ∀ n, nfCoeff ab n = 0 := fun n => by
    apply hv
    have := hall n
    rw [termOrder] at this
    exact (WithTop.add_eq_top.mp this).resolve_right (ENat.coe_ne_top _)
  have ha : ab.1 = 0 := by
    ext i; simpa using hcoef (i : ℤ)
  have hb' : ab.2 = 0 := by
    ext j
    cases j with
    | zero => simpa using hb
    | succ j => simpa using hcoef (Int.negSucc j)
  have h0 : inU ab.1 + inV ab.2 = 0 := by
    ext d; rw [coeff_inU_add_inV, ha, hb']; simp
  rw [h0, map_zero]

section Scaled
variable [IsDomain W] [IsDiscreteValuationRing W]

noncomputable abbrev vq (W : Type u) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] (q : ℕ) : W → ℕ∞ :=
  fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w

theorem vq_zero (q : ℕ) (hq : 1 ≤ q) : vq W q 0 = ⊤ := by
  simp only [vq, AddValuation.map_zero]
  exact WithTop.mul_top (Nat.cast_ne_zero.mpr (by omega))

theorem vq_eq_top (q : ℕ) (c : W) (h : vq W q c = ⊤) : c = 0 := by
  simp only [vq] at h
  rcases WithTop.mul_eq_top_iff.mp h with ⟨-, h2⟩ | ⟨h1, -⟩
  · exact IsDiscreteValuationRing.addVal_eq_top_iff.mp h2
  · exact absurd h1 (ENat.coe_ne_top q)

noncomputable def vqAddVal (W : Type u) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] (q : ℕ) (hq : 1 ≤ q) :
    AddValuation W ℕ∞ :=
  AddValuation.of (vq W q) (vq_zero q hq) (by simp [vq])
    (fun x y => by
      simp only [vq]
      rw [← mul_min]
      exact mul_le_mul_right (AddValuation.map_add _ x y) _)
    (fun x y => by simp only [vq, AddValuation.map_mul, mul_add])

theorem vqAddVal_apply (q : ℕ) (hq : 1 ≤ q) (w : W) : vqAddVal W q hq w = vq W q w := rfl

theorem coe_vqAddVal (q : ℕ) (hq : 1 ≤ q) : (vqAddVal W q hq : W → ℕ∞) = vq W q := rfl

theorem gaussOrder_scaled_eq_repGaussOrder_normalForm [IsAdicComplete (maximalIdeal W) W]
    (ϖ : W) (hϖ : Irreducible ϖ) (e : ℕ) (he : 1 ≤ e) (q : ℕ) (hq : 1 ≤ q)
    (x : UVCrossingModel W (ϖ ^ e))
    (ab : PowerSeries W × PowerSeries W) (hb : PowerSeries.constantCoeff ab.2 = 0)
    (habx : mk (ϖ ^ e) (inU ab.1 + inV ab.2) = x) (p : ℕ) (hp : p ≤ q * e) :
    gaussOrder (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (ϖ ^ e) (q * e) p x =
      repGaussOrder (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (q * e) p (inU ab.1 + inV ab.2) := by
  classical
  have hmax : IsLocalRing.maximalIdeal W = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  haveI : IsAdicComplete (Ideal.span {ϖ}) W := hmax ▸ (inferInstance : IsAdicComplete (IsLocalRing.maximalIdeal W) W)
  set v : AddValuation W ℕ∞ := vqAddVal W q hq with hvdef
  have hv : (v : W → ℕ∞) = fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w := rfl
  rw [← hv]
  have hqe : 1 ≤ q * e := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hπ : (((q * e : ℕ) : ℕ∞)) ≤ v (ϖ ^ e) := by
    change ((q * e : ℕ) : ℕ∞) ≤ (q : ℕ∞) * IsDiscreteValuationRing.addVal W (ϖ ^ e)
    rw [IsDiscreteValuationRing.addVal_pow, IsDiscreteValuationRing.addVal_uniformizer hϖ, nsmul_eq_mul, mul_one,
      Nat.cast_mul]
  subst habx
  refine le_antisymm ?_ (repGaussOrder_le_gaussOrder v (ϖ ^ e) (q * e) p _)
  rw [gaussOrder_le_iff]
  intro F hF
  obtain ⟨H', hH', hmk'⟩ := exists_normalForm_rec ϖ e he F
  have huniq := normalForm_unique ϖ e he (PowerSeries.mk fun i => H' i 0)
    (PowerSeries.mk fun j => if j = 0 then 0 else H' 0 j) ab.1 ab.2 (by simp) hb (by rw [hmk', hF])
  have hle := repGaussOrder_le_normalForm v (ϖ ^ e) (q * e) p hqe hp hπ F hH'
  rw [huniq.1, huniq.2] at hle
  exact hle

theorem gaussOrder_scaled_eq_iInf_termOrder [IsAdicComplete (maximalIdeal W) W]
    (ϖ : W) (hϖ : Irreducible ϖ) (e : ℕ) (he : 1 ≤ e) (q : ℕ) (hq : 1 ≤ q)
    (x : UVCrossingModel W (ϖ ^ e))
    (ab : PowerSeries W × PowerSeries W) (hb : PowerSeries.constantCoeff ab.2 = 0)
    (habx : mk (ϖ ^ e) (inU ab.1 + inV ab.2) = x) (p : ℕ) (hp : p ≤ q * e) :
    gaussOrder (vq W q) (ϖ ^ e) (q * e) p x = ⨅ n : ℤ, termOrder (vq W q) (q * e) p ab n := by
  rw [show vq W q = fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w from rfl,
    gaussOrder_scaled_eq_repGaussOrder_normalForm ϖ hϖ e he q hq x ab hb habx p hp,
    repGaussOrder_normalForm_eq_iInf_termOrder _ (vq_zero q hq) _ p ab hb]

theorem dominantIndices_finite_nonempty [IsAdicComplete (maximalIdeal W) W]
    (ϖ : W) (hϖ : Irreducible ϖ) (e : ℕ) (he : 1 ≤ e) (q : ℕ) (hq : 1 ≤ q)
    (x : UVCrossingModel W (ϖ ^ e)) (hx : x ≠ 0)
    (ab : PowerSeries W × PowerSeries W) (hb : PowerSeries.constantCoeff ab.2 = 0)
    (habx : mk (ϖ ^ e) (inU ab.1 + inV ab.2) = x) (p : ℕ) (hp1 : 1 ≤ p) (hpe : p + 1 ≤ q * e) :
    (dominantIndices (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (q * e) p ab).Finite ∧
      (dominantIndices (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (q * e) p ab).Nonempty := by
  change (dominantIndices (vq W q) (q * e) p ab).Finite ∧ (dominantIndices (vq W q) (q * e) p ab).Nonempty
  have hx' : mk (ϖ ^ e) (inU ab.1 + inV ab.2) ≠ 0 := habx ▸ hx
  have hfin := iInf_termOrder_lt_top (vq W q) (vq_eq_top q) (ϖ ^ e) (q * e) p ab hb hx'
  obtain ⟨lb, hlb⟩ := dominantIndices_bddBelow (vq W q) (vq_zero q hq) (q * e) p (by omega) ab hb hfin
  obtain ⟨ub, hub⟩ := dominantIndices_bddAbove (vq W q) (vq_zero q hq) (q * e) p (by omega) ab hb hfin
  exact ⟨(Set.finite_Icc lb ub).subset fun n hn => ⟨hlb hn, hub hn⟩,
    dominantIndices_nonempty _ (vq_zero q hq) _ p ab hb⟩

omit [IsDomain W] [IsDiscreteValuationRing W] in
theorem toNat_sub_toNat_of_add_eq {A B : ℕ∞} (hA : A < ⊤) (hB : B < ⊤) {m n : ℕ}
    (h : A + (m : ℕ∞) = B + (n : ℕ∞)) : (A.toNat : ℤ) - B.toNat = n - m := by
  obtain ⟨a, rfl⟩ := ENat.ne_top_iff_exists.mp hA.ne
  obtain ⟨b, rfl⟩ := ENat.ne_top_iff_exists.mp hB.ne
  have : a + m = b + n := by exact_mod_cast h
  simp only [ENat.toNat_coe]
  omega

theorem gaussOrder_succ_sub_eq_sInf_dominantIndices [IsAdicComplete (maximalIdeal W) W]
    (ϖ : W) (hϖ : Irreducible ϖ) (e : ℕ) (he : 1 ≤ e) (q : ℕ) (hq : 1 ≤ q)
    (x : UVCrossingModel W (ϖ ^ e)) (hx : x ≠ 0)
    (ab : PowerSeries W × PowerSeries W) (hb : PowerSeries.constantCoeff ab.2 = 0)
    (habx : mk (ϖ ^ e) (inU ab.1 + inV ab.2) = x) (p : ℕ) (hpe : p + 1 ≤ q * e)
    (hright : sInf (dominantIndices (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (q * e) p ab) ∈
      dominantIndices (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (q * e) (p + 1) ab) :
    ((gaussOrder (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (ϖ ^ e) (q * e) (p + 1) x).toNat : ℤ) -
        (gaussOrder (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (ϖ ^ e) (q * e) p x).toNat =
      sInf (dominantIndices (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (q * e) p ab) := by
  change ((gaussOrder (vq W q) (ϖ ^ e) (q * e) (p + 1) x).toNat : ℤ) - (gaussOrder (vq W q) (ϖ ^ e) (q * e) p x).toNat
    = sInf (dominantIndices (vq W q) (q * e) p ab)
  change sInf (dominantIndices (vq W q) (q * e) p ab) ∈ dominantIndices (vq W q) (q * e) (p + 1) ab at hright
  set m := sInf (dominantIndices (vq W q) (q * e) p ab)
  have hx' : mk (ϖ ^ e) (inU ab.1 + inV ab.2) ≠ 0 := habx ▸ hx
  have h0 := vq_zero (W := W) q hq
  have hfin_t := iInf_termOrder_lt_top (vq W q) (vq_eq_top q) (ϖ ^ e) (q * e) p ab hb hx'
  have hfin_s := iInf_termOrder_lt_top (vq W q) (vq_eq_top q) (ϖ ^ e) (q * e) (p + 1) ab hb hx'
  have hm : m ∈ dominantIndices (vq W q) (q * e) p ab :=
    Int.csInf_mem (dominantIndices_nonempty _ h0 _ p ab hb) (dominantIndices_bddBelow _ h0 _ p (by omega) ab hb hfin_t)
  rw [mem_dominantIndices_iff _ h0 _ _ ab hb] at hm hright
  rw [gaussOrder_scaled_eq_iInf_termOrder ϖ hϖ e he q hq x ab hb habx (p + 1) hpe,
    gaussOrder_scaled_eq_iInf_termOrder ϖ hϖ e he q hq x ab hb habx p (by omega), ← hm, ← hright]
  have hslope := termOrder_succ_add (vq W q) (q * e) p hpe ab m
  have := toNat_sub_toNat_of_add_eq (hright ▸ hfin_s) (hm ▸ hfin_t) hslope
  rw [this]; omega

theorem gaussOrder_sub_pred_eq_sSup_dominantIndices [IsAdicComplete (maximalIdeal W) W]
    (ϖ : W) (hϖ : Irreducible ϖ) (e : ℕ) (he : 1 ≤ e) (q : ℕ) (hq : 1 ≤ q)
    (x : UVCrossingModel W (ϖ ^ e)) (hx : x ≠ 0)
    (ab : PowerSeries W × PowerSeries W) (hb : PowerSeries.constantCoeff ab.2 = 0)
    (habx : mk (ϖ ^ e) (inU ab.1 + inV ab.2) = x) (p : ℕ) (hp1 : 1 ≤ p) (hpe : p ≤ q * e)
    (hleft : sSup (dominantIndices (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (q * e) p ab) ∈
      dominantIndices (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (q * e) (p - 1) ab) :
    ((gaussOrder (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (ϖ ^ e) (q * e) p x).toNat : ℤ) -
        (gaussOrder (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (ϖ ^ e) (q * e) (p - 1) x).toNat =
      sSup (dominantIndices (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (q * e) p ab) := by
  change ((gaussOrder (vq W q) (ϖ ^ e) (q * e) p x).toNat : ℤ) - (gaussOrder (vq W q) (ϖ ^ e) (q * e) (p - 1) x).toNat
    = sSup (dominantIndices (vq W q) (q * e) p ab)
  change sSup (dominantIndices (vq W q) (q * e) p ab) ∈ dominantIndices (vq W q) (q * e) (p - 1) ab at hleft
  set M := sSup (dominantIndices (vq W q) (q * e) p ab)
  have hx' : mk (ϖ ^ e) (inU ab.1 + inV ab.2) ≠ 0 := habx ▸ hx
  have h0 := vq_zero (W := W) q hq
  have hfin_t := iInf_termOrder_lt_top (vq W q) (vq_eq_top q) (ϖ ^ e) (q * e) p ab hb hx'
  have hfin_p := iInf_termOrder_lt_top (vq W q) (vq_eq_top q) (ϖ ^ e) (q * e) (p - 1) ab hb hx'
  have hM : M ∈ dominantIndices (vq W q) (q * e) p ab :=
    Int.csSup_mem (dominantIndices_nonempty _ h0 _ p ab hb) (dominantIndices_bddAbove _ h0 _ p (by omega) ab hb hfin_t)
  rw [mem_dominantIndices_iff _ h0 _ _ ab hb] at hM hleft
  rw [gaussOrder_scaled_eq_iInf_termOrder ϖ hϖ e he q hq x ab hb habx p hpe,
    gaussOrder_scaled_eq_iInf_termOrder ϖ hϖ e he q hq x ab hb habx (p - 1) (by omega), ← hM, ← hleft]
  have hp' : p - 1 + 1 = p := by omega
  have hslope := termOrder_succ_add (vq W q) (q * e) (p - 1) (by omega) ab M
  rw [hp'] at hslope
  have := toNat_sub_toNat_of_add_eq (hM ▸ hfin_t) (hleft ▸ hfin_p) hslope
  rw [this]; omega

theorem gaussOrder_slopeDrop_eq_circleIndexDrop [IsAdicComplete (maximalIdeal W) W]
    (ϖ : W) (hϖ : Irreducible ϖ) (e : ℕ) (he : 1 ≤ e) (q : ℕ) (hq : 1 ≤ q)
    (x : UVCrossingModel W (ϖ ^ e)) (hx : x ≠ 0)
    (ab : PowerSeries W × PowerSeries W) (hb : PowerSeries.constantCoeff ab.2 = 0)
    (habx : mk (ϖ ^ e) (inU ab.1 + inV ab.2) = x) (p : ℕ) (hp1 : 1 ≤ p) (hpe : p + 1 ≤ q * e)
    (hright : sInf (dominantIndices (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (q * e) p ab) ∈
      dominantIndices (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (q * e) (p + 1) ab)
    (hleft : sSup (dominantIndices (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (q * e) p ab) ∈
      dominantIndices (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (q * e) (p - 1) ab) :
    (((gaussOrder (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (ϖ ^ e) (q * e) p x).toNat : ℤ) -
          (gaussOrder (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (ϖ ^ e) (q * e) (p - 1) x).toNat) -
        (((gaussOrder (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (ϖ ^ e) (q * e) (p + 1) x).toNat : ℤ) -
          (gaussOrder (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (ϖ ^ e) (q * e) p x).toNat) =
      circleIndexDrop (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (q * e) p ab := by
  rw [gaussOrder_sub_pred_eq_sSup_dominantIndices ϖ hϖ e he q hq x hx ab hb habx p hp1 (by omega) hleft,
    gaussOrder_succ_sub_eq_sInf_dominantIndices ϖ hϖ e he q hq x hx ab hb habx p hpe hright, circleIndexDrop]
  obtain ⟨hfin, m, hm⟩ := dominantIndices_finite_nonempty ϖ hϖ e he q hq x hx ab hb habx p hp1 hpe
  have hle := le_trans (csInf_le hfin.bddBelow hm) (le_csSup hfin.bddAbove hm)
  omega

end Scaled

end SlopeLawSol
p2m_reactivate "P2MW.S_ModularCurve_UVCrossingModel_sInf_dominantIndices_mul_and_sSup_dominantIndices_mul.SlopeLawSol"

p2m_open "ModularCurve~UVCrossingModel.dominantIndices_scale P2MW.S_ModularCurve_UVCrossingModel_sInf_dominantIndices_mul_and_sSup_dominantIndices_mul.ModularCurve ModularCurve.UVCrossingModel~dominantIndices_scale~repGaussOrder_normalForm_eq_iInf_termOrder P2MW.S_ModularCurve_UVCrossingModel_sInf_dominantIndices_mul_and_sSup_dominantIndices_mul.ModularCurve.UVCrossingModel IsLocalRing"

namespace ModularCurve
p2m_export "ModularCurve" "UVCrossingModel UVCrossingModel.isIntegrallyClosed_of_uniformizer_pow_of_isAdicComplete"
namespace UVCrossingModel
p2m_export "ModularCurve.UVCrossingModel" "mk U V mk_surjective S inU inV coeff_inU coeff_inV annulusWeight repGaussOrder gaussOrder repGaussOrder_le le_repGaussOrder_iff repGaussOrder_le_gaussOrder gaussOrder_le_iff nfCoeff nfExponent termOrder dominantIndices circleIndexDrop gaussOrder_mul_scale exists_forall_factorial_dvd_sInf_dominantIndices_mem_succ gaussOrder_succ_sub_eq_sInf_dominantIndices gaussOrder_sub_pred_eq_sSup_dominantIndices isIntegrallyClosed_of_uniformizer_pow_of_isAdicComplete"
p2m_open "ModularCurve.UVCrossingModel~dominantIndices_scale~repGaussOrder_normalForm_eq_iInf_termOrder ModularCurve~UVCrossingModel.dominantIndices_scale"

section DominantIndicesScale
variable {W : Type u} [CommRing W]

theorem enat_map_iInf_eq_of_monotone {ι : Type*} [Nonempty ι] (g : ℕ∞ → ℕ∞) (hg : Monotone g) (f : ι → ℕ∞) :
    g (⨅ i, f i) = ⨅ i, g (f i) := by
  apply le_antisymm
  · exact le_iInf fun i => hg (iInf_le f i)
  · obtain ⟨i, hi⟩ := ciInf_mem f
    rw [← hi]
    exact iInf_le (fun i => g (f i)) i

theorem enat_natCast_mul_left_cancel (q : ℕ) (hq : 1 ≤ q) {a b : ℕ∞} (h : (q : ℕ∞) * a = (q : ℕ∞) * b) :
    a = b := by
  have hq0 : (q : ℕ∞) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  induction a using ENat.recTopCoe with
  | top =>
    induction b using ENat.recTopCoe with
    | top => rfl
    | coe b =>
      exfalso
      rw [ENat.mul_top hq0, ← Nat.cast_mul] at h
      exact ENat.coe_ne_top _ h.symm
  | coe a =>
    induction b using ENat.recTopCoe with
    | top =>
      exfalso
      rw [ENat.mul_top hq0, ← Nat.cast_mul] at h
      exact ENat.coe_ne_top _ h
    | coe b =>
      rw [← Nat.cast_mul, ← Nat.cast_mul] at h
      have h' : q * a = q * b := by exact_mod_cast h
      exact_mod_cast Nat.eq_of_mul_eq_mul_left (by omega) h'

theorem annulusWeight_scale (q E t : ℕ) (d : Fin 2 →₀ ℕ) :
    annulusWeight (q * E) (q * t) d = q * annulusWeight E t d := by
  simp only [annulusWeight, ← mul_tsub]; ring

theorem repGaussOrder_scale (v : W → ℕ∞) (E t q : ℕ) (F : MvPowerSeries (Fin 2) W) :
    repGaussOrder (fun w => (q : ℕ∞) * v w) (q * E) (q * t) F = (q : ℕ∞) * repGaussOrder v E t F := by
  simp only [repGaussOrder, annulusWeight_scale, Nat.cast_mul, ← mul_add]
  exact (enat_map_iInf_eq_of_monotone (fun x => (q : ℕ∞) * x) (fun a b h => mul_le_mul_right h _) _).symm

theorem termOrder_scale (v : W → ℕ∞) (E t q : ℕ) (ab : PowerSeries W × PowerSeries W) (n : ℤ) :
    termOrder (fun w => (q : ℕ∞) * v w) (q * E) (q * t) ab n = (q : ℕ∞) * termOrder v E t ab n := by
  simp only [termOrder, annulusWeight_scale, Nat.cast_mul, mul_add]

theorem dominantIndices_scale (v : W → ℕ∞) (E t q : ℕ) (hq : 1 ≤ q) (ab : PowerSeries W × PowerSeries W) :
    dominantIndices (fun w => (q : ℕ∞) * v w) (q * E) (q * t) ab = dominantIndices v E t ab := by
  ext n
  simp only [dominantIndices, Set.mem_setOf_eq, termOrder_scale, repGaussOrder_scale]
  exact ⟨enat_natCast_mul_left_cancel q hq, fun h => by rw [h]⟩

end DominantIndicesScale
p2m_reactivate "P2MW.S_ModularCurve_UVCrossingModel_sInf_dominantIndices_mul_and_sSup_dominantIndices_mul.SlopeLawSol"

end ModularCurve.UVCrossingModel
p2m_reactivate "P2MW.S_ModularCurve_UVCrossingModel_sInf_dominantIndices_mul_and_sSup_dominantIndices_mul.SlopeLawSol"
p2m_reactivate "P2MW.S_ModularCurve_UVCrossingModel_sInf_dominantIndices_mul_and_sSup_dominantIndices_mul.SlopeLawSol"

namespace P1Arch

p2m_open "ModularCurve~UVCrossingModel.dominantIndices_scale P2MW.S_ModularCurve_UVCrossingModel_sInf_dominantIndices_mul_and_sSup_dominantIndices_mul.ModularCurve ModularCurve.UVCrossingModel~dominantIndices_scale~repGaussOrder_normalForm_eq_iInf_termOrder P2MW.S_ModularCurve_UVCrossingModel_sInf_dominantIndices_mul_and_sSup_dominantIndices_mul.ModularCurve.UVCrossingModel"

variable {W : Type u} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]

local notation "addv" => (IsDiscreteValuationRing.addVal W : W → ℕ∞)

theorem dominantIndices_scaled_zero (q e : ℕ) (hq : 1 ≤ q) (ab : PowerSeries W × PowerSeries W) :
    dominantIndices (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (q * e) 0 ab =
      dominantIndices addv e 0 ab := by
  simpa using dominantIndices_scale addv e 0 q hq ab

theorem dominantIndices_scaled_top (q e : ℕ) (hq : 1 ≤ q) (ab : PowerSeries W × PowerSeries W) :
    dominantIndices (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (q * e) (q * e) ab =
      dominantIndices addv e e ab :=
  dominantIndices_scale addv e e q hq ab

end P1Arch
p2m_reactivate "P2MW.S_ModularCurve_UVCrossingModel_sInf_dominantIndices_mul_and_sSup_dominantIndices_mul.SlopeLawSol"

namespace P1Win
p2m_open "ModularCurve~UVCrossingModel.dominantIndices_scale P2MW.S_ModularCurve_UVCrossingModel_sInf_dominantIndices_mul_and_sSup_dominantIndices_mul.ModularCurve ModularCurve.UVCrossingModel~dominantIndices_scale~repGaussOrder_normalForm_eq_iInf_termOrder P2MW.S_ModularCurve_UVCrossingModel_sInf_dominantIndices_mul_and_sSup_dominantIndices_mul.ModularCurve.UVCrossingModel IsLocalRing"

section GaussPow
variable {W : Type u} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [IsAdicComplete (maximalIdeal W) W]

theorem gaussOrder_scale_pow (ϖ : W) (hϖ : Irreducible ϖ) (e : ℕ) (he : 1 ≤ e) (q : ℕ) (hq : 1 ≤ q)
    (x : UVCrossingModel W (ϖ ^ e)) (p : ℕ) (hp : p ≤ q * e) (k : ℕ) (hk : 1 ≤ k) :
    gaussOrder (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (ϖ ^ e) (q * e) p (x ^ k) =
      k • gaussOrder (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (ϖ ^ e) (q * e) p x := by
  induction k, hk using Nat.le_induction with
  | base => rw [pow_one, one_smul]
  | succ k hk ih => rw [pow_succ, gaussOrder_mul_scale ϖ hϖ e he q hq _ _ p hp, ih, succ_nsmul]

theorem gaussOrder_scale_lt_top (ϖ : W) (hϖ : Irreducible ϖ) (e : ℕ) (he : 1 ≤ e) (q : ℕ) (hq : 1 ≤ q)
    (z : UVCrossingModel W (ϖ ^ e)) (abz : PowerSeries W × PowerSeries W)
    (hbz : PowerSeries.constantCoeff abz.2 = 0) (habz : mk (ϖ ^ e) (inU abz.1 + inV abz.2) = z) (hz : z ≠ 0)
    (p : ℕ) (hp : p ≤ q * e) :
    gaussOrder (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (ϖ ^ e) (q * e) p z < ⊤ := by
  have h := SlopeLawSol.gaussOrder_scaled_eq_iInf_termOrder ϖ hϖ e he q hq z abz hbz habz p hp
  change gaussOrder (SlopeLawSol.vq W q) (ϖ ^ e) (q * e) p z < ⊤
  rw [h]
  exact SlopeLawSol.iInf_termOrder_lt_top (SlopeLawSol.vq W q) (SlopeLawSol.vq_eq_top q) (ϖ ^ e) (q * e) p abz hbz
    (by rw [habz]; exact hz)

omit [IsAdicComplete (maximalIdeal W) W] in
theorem toNat_nsmul_of_lt_top {G : ℕ∞} (hG : G < ⊤) (k : ℕ) : ((k • G).toNat : ℤ) = k * (G.toNat : ℤ) := by
  obtain ⟨g, rfl⟩ := ENat.ne_top_iff_exists.mp hG.ne
  rw [nsmul_eq_mul, ← Nat.cast_mul, ENat.toNat_coe, ENat.toNat_coe]
  push_cast
  ring

omit [IsAdicComplete (maximalIdeal W) W] in

theorem scale_scale_fun (q r : ℕ) :
    (fun w : W => (r : ℕ∞) * ((fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) w)) =
      fun w => ((r * q : ℕ) : ℕ∞) * IsDiscreteValuationRing.addVal W w := by
  funext w
  simp only [Nat.cast_mul, mul_assoc]

theorem sInf_sSup_dominantIndices_normalForm_pow
    {W : Type u} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [IsAdicComplete (maximalIdeal W) W]
    (ϖ : W) (hϖ : Irreducible ϖ) (e : ℕ) (he : 1 ≤ e) (q : ℕ) (hq : 1 ≤ q)
    (x : UVCrossingModel W (ϖ ^ e)) (hx : x ≠ 0)
    (ab : PowerSeries W × PowerSeries W) (hb : PowerSeries.constantCoeff ab.2 = 0)
    (habx : mk (ϖ ^ e) (inU ab.1 + inV ab.2) = x)
    (k : ℕ) (hk : 1 ≤ k)
    (abk : PowerSeries W × PowerSeries W) (hbk : PowerSeries.constantCoeff abk.2 = 0)
    (habxk : mk (ϖ ^ e) (inU abk.1 + inV abk.2) = x ^ k)
    (p : ℕ) (hp1 : 1 ≤ p) (hpe : p + 1 ≤ q * e) :
    sInf (dominantIndices (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (q * e) p abk) =
        k * sInf (dominantIndices (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (q * e) p ab) ∧
      sSup (dominantIndices (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (q * e) p abk) =
        k * sSup (dominantIndices (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (q * e) p ab) := by
  classical
  set v : W → ℕ∞ := fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w with hvdef
  have hv0 : v 0 = ⊤ := by
    simp only [hvdef, AddValuation.map_zero]
    exact WithTop.mul_top (Nat.cast_ne_zero.mpr (by omega))
  haveI : IsDomain (UVCrossingModel W (ϖ ^ e)) :=
    (ModularCurve.UVCrossingModel.isIntegrallyClosed_of_uniformizer_pow_of_isAdicComplete ϖ hϖ e he).1
  have hxk : x ^ k ≠ 0 := pow_ne_zero k hx
  have hqe : 1 ≤ q * e := by omega

  have hne : ∀ (z : UVCrossingModel W (ϖ ^ e)) (abz : PowerSeries W × PowerSeries W),
      PowerSeries.constantCoeff abz.2 = 0 → mk (ϖ ^ e) (inU abz.1 + inV abz.2) = z → z ≠ 0 →
      ∃ n : ℤ, v (nfCoeff abz n) ≠ ⊤ := by
    intro z abz hbz habz hz
    have h := SlopeLawSol.iInf_termOrder_lt_top (SlopeLawSol.vq W q) (SlopeLawSol.vq_eq_top q) (ϖ ^ e) (q * e) 0 abz
      hbz (by rw [habz]; exact hz)
    by_contra hall
    push Not at hall
    apply h.ne
    rw [iInf_eq_top]
    intro n
    rw [termOrder]
    change v (nfCoeff abz n) + _ = ⊤
    rw [hall n, top_add]

  obtain ⟨N₁, K₁⟩ := exists_forall_factorial_dvd_sInf_dominantIndices_mem_succ v hv0 (q * e) hqe ab hb
    (hne x ab hb habx hx)
  obtain ⟨N₂, K₂⟩ := exists_forall_factorial_dvd_sInf_dominantIndices_mem_succ v hv0 (q * e) hqe abk hbk
    (hne (x ^ k) abk hbk habxk hxk)
  set r := Nat.factorial (N₁ + N₂) with hrdef
  have hr : 1 ≤ r := Nat.factorial_pos _
  obtain ⟨K₁b, K₁t⟩ := K₁ r hr (Nat.factorial_dvd_factorial (by omega))
  obtain ⟨K₂b, K₂t⟩ := K₂ r hr (Nat.factorial_dvd_factorial (by omega))

  have hfun : (fun w : W => (r : ℕ∞) * v w) = fun w => ((r * q : ℕ) : ℕ∞) * IsDiscreteValuationRing.addVal W w :=
    scale_scale_fun q r
  have hE : r * (q * e) = (r * q) * e := by ring
  have hQ : 1 ≤ r * q := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hS1 : 1 ≤ r * p := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hSE : r * p + 1 ≤ (r * q) * e := by nlinarith
  have hSE' : r * p ≤ (r * q) * e := by omega

  have P₁b := K₁b (r * p) (by rw [hE]; exact hSE)
  have P₂b := K₂b (r * p) (by rw [hE]; exact hSE)
  have P₁t := K₁t (r * p) hS1 (by rw [hE]; exact hSE')
  have P₂t := K₂t (r * p) hS1 (by rw [hE]; exact hSE')
  rw [hfun, hE] at P₁b P₂b P₁t P₂t

  have Dx := gaussOrder_succ_sub_eq_sInf_dominantIndices ϖ hϖ e he (r * q) hQ x hx ab hb habx (r * p) hSE P₁b
  have Dk := gaussOrder_succ_sub_eq_sInf_dominantIndices ϖ hϖ e he (r * q) hQ (x ^ k) hxk abk hbk habxk (r * p) hSE P₂b
  have Ux := gaussOrder_sub_pred_eq_sSup_dominantIndices ϖ hϖ e he (r * q) hQ x hx ab hb habx (r * p) hS1 hSE' P₁t
  have Uk := gaussOrder_sub_pred_eq_sSup_dominantIndices ϖ hϖ e he (r * q) hQ (x ^ k) hxk abk hbk habxk (r * p) hS1 hSE' P₂t

  have Gs := gaussOrder_scale_pow ϖ hϖ e he (r * q) hQ x (r * p) hSE' k hk
  have Gs1 := gaussOrder_scale_pow ϖ hϖ e he (r * q) hQ x (r * p + 1) hSE k hk
  have Gp := gaussOrder_scale_pow ϖ hϖ e he (r * q) hQ x (r * p - 1) (by omega) k hk
  have fx := fun t ht => gaussOrder_scale_lt_top ϖ hϖ e he (r * q) hQ x ab hb habx hx t ht
  rw [Gs1, Gs, toNat_nsmul_of_lt_top (fx _ hSE), toNat_nsmul_of_lt_top (fx _ hSE')] at Dk
  rw [Gs, Gp, toNat_nsmul_of_lt_top (fx _ hSE'), toNat_nsmul_of_lt_top (fx _ (by omega))] at Uk

  have Sc : ∀ ab₀ : PowerSeries W × PowerSeries W,
      dominantIndices (fun w => ((r * q : ℕ) : ℕ∞) * IsDiscreteValuationRing.addVal W w) ((r * q) * e) (r * p) ab₀ =
        dominantIndices v (q * e) p ab₀ := by
    intro ab₀
    rw [← hfun, ← hE]
    exact dominantIndices_scale v (q * e) p r hr ab₀
  rw [Sc] at Dx Dk Ux Uk
  refine ⟨?_, ?_⟩
  · rw [← Dk, ← Dx]; ring
  · rw [← Uk, ← Ux]; ring

theorem circleIndexDrop_normalForm_pow
    {W : Type u} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [IsAdicComplete (maximalIdeal W) W]
    (ϖ : W) (hϖ : Irreducible ϖ) (e : ℕ) (he : 1 ≤ e) (q : ℕ) (hq : 1 ≤ q)
    (x : UVCrossingModel W (ϖ ^ e)) (hx : x ≠ 0)
    (ab : PowerSeries W × PowerSeries W) (hb : PowerSeries.constantCoeff ab.2 = 0)
    (habx : mk (ϖ ^ e) (inU ab.1 + inV ab.2) = x)
    (k : ℕ) (hk : 1 ≤ k)
    (abk : PowerSeries W × PowerSeries W) (hbk : PowerSeries.constantCoeff abk.2 = 0)
    (habxk : mk (ϖ ^ e) (inU abk.1 + inV abk.2) = x ^ k)
    (p : ℕ) (hp1 : 1 ≤ p) (hpe : p + 1 ≤ q * e) :
    circleIndexDrop (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (q * e) p abk =
      k * circleIndexDrop (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (q * e) p ab := by
  obtain ⟨h1, h2⟩ := sInf_sSup_dominantIndices_normalForm_pow ϖ hϖ e he q hq x hx ab hb habx k hk abk hbk habxk p hp1 hpe
  unfold circleIndexDrop
  rw [h1, h2, ← mul_sub]
  rcases le_or_gt 0 (sSup (dominantIndices (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (q * e) p ab) -
      sInf (dominantIndices (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (q * e) p ab)) with h | h
  · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le h
    rw [hd, ← Nat.cast_mul, Int.toNat_natCast, Int.toNat_natCast]
  · rw [Int.toNat_of_nonpos (le_of_lt h), mul_zero, Int.toNat_of_nonpos]
    exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg k) (le_of_lt h)

end GaussPow
p2m_reactivate "P2MW.S_ModularCurve_UVCrossingModel_sInf_dominantIndices_mul_and_sSup_dominantIndices_mul.SlopeLawSol"
end P1Win
p2m_reactivate "P2MW.S_ModularCurve_UVCrossingModel_sInf_dominantIndices_mul_and_sSup_dominantIndices_mul.SlopeLawSol"

namespace P1Win
section GaussProd
p2m_open "ModularCurve~UVCrossingModel.dominantIndices_scale P2MW.S_ModularCurve_UVCrossingModel_sInf_dominantIndices_mul_and_sSup_dominantIndices_mul.ModularCurve ModularCurve.UVCrossingModel~dominantIndices_scale~repGaussOrder_normalForm_eq_iInf_termOrder P2MW.S_ModularCurve_UVCrossingModel_sInf_dominantIndices_mul_and_sSup_dominantIndices_mul.ModularCurve.UVCrossingModel IsLocalRing"

variable {W : Type u} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]

theorem toNat_add_of_lt_top {G H : ℕ∞} (hG : G < ⊤) (hH : H < ⊤) :
    ((G + H).toNat : ℤ) = (G.toNat : ℤ) + (H.toNat : ℤ) := by
  obtain ⟨g, rfl⟩ := ENat.ne_top_iff_exists.mp hG.ne
  obtain ⟨h, rfl⟩ := ENat.ne_top_iff_exists.mp hH.ne
  rw [← Nat.cast_add, ENat.toNat_coe, ENat.toNat_coe, ENat.toNat_coe]
  push_cast
  ring

variable [IsAdicComplete (maximalIdeal W) W]

theorem exists_nfCoeff_ne_top (ϖ : W) (hϖ : Irreducible ϖ) (e : ℕ) (he : 1 ≤ e) (q : ℕ) (hq : 1 ≤ q)
    (z : UVCrossingModel W (ϖ ^ e)) (abz : PowerSeries W × PowerSeries W)
    (hbz : PowerSeries.constantCoeff abz.2 = 0) (habz : mk (ϖ ^ e) (inU abz.1 + inV abz.2) = z) (hz : z ≠ 0) :
    ∃ n : ℤ, (q : ℕ∞) * IsDiscreteValuationRing.addVal W (nfCoeff abz n) ≠ ⊤ := by
  have h := SlopeLawSol.iInf_termOrder_lt_top (SlopeLawSol.vq W q) (SlopeLawSol.vq_eq_top q) (ϖ ^ e) (q * e) 0 abz
    hbz (by rw [habz]; exact hz)
  by_contra hall
  push Not at hall
  apply h.ne
  rw [iInf_eq_top]
  intro n
  rw [termOrder]
  change (q : ℕ∞) * IsDiscreteValuationRing.addVal W (nfCoeff abz n) + _ = ⊤
  rw [hall n, top_add]

theorem sInf_dominantIndices_normalForm_mul
    (ϖ : W) (hϖ : Irreducible ϖ) (e : ℕ) (he : 1 ≤ e) (q : ℕ) (hq : 1 ≤ q)
    (x : UVCrossingModel W (ϖ ^ e)) (hx : x ≠ 0)
    (ab : PowerSeries W × PowerSeries W) (hb : PowerSeries.constantCoeff ab.2 = 0)
    (habx : mk (ϖ ^ e) (inU ab.1 + inV ab.2) = x)
    (y : UVCrossingModel W (ϖ ^ e)) (hy : y ≠ 0)
    (ab' : PowerSeries W × PowerSeries W) (hb' : PowerSeries.constantCoeff ab'.2 = 0)
    (haby : mk (ϖ ^ e) (inU ab'.1 + inV ab'.2) = y)
    (ab'' : PowerSeries W × PowerSeries W) (hb'' : PowerSeries.constantCoeff ab''.2 = 0)
    (habxy : mk (ϖ ^ e) (inU ab''.1 + inV ab''.2) = x * y)
    (p : ℕ) (hpe : p + 1 ≤ q * e) :
    sInf (dominantIndices (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (q * e) p ab'') =
      sInf (dominantIndices (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (q * e) p ab) +
        sInf (dominantIndices (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (q * e) p ab') := by
  classical
  set v : W → ℕ∞ := fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w with hvdef
  have hv0 : v 0 = ⊤ := by
    simp only [hvdef, AddValuation.map_zero]
    exact WithTop.mul_top (Nat.cast_ne_zero.mpr (by omega))
  haveI : IsDomain (UVCrossingModel W (ϖ ^ e)) :=
    (ModularCurve.UVCrossingModel.isIntegrallyClosed_of_uniformizer_pow_of_isAdicComplete ϖ hϖ e he).1
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  have hqe : 1 ≤ q * e := by omega

  obtain ⟨N₁, K₁⟩ := exists_forall_factorial_dvd_sInf_dominantIndices_mem_succ v hv0 (q * e) hqe ab hb
    (exists_nfCoeff_ne_top ϖ hϖ e he q hq x ab hb habx hx)
  obtain ⟨N₂, K₂⟩ := exists_forall_factorial_dvd_sInf_dominantIndices_mem_succ v hv0 (q * e) hqe ab' hb'
    (exists_nfCoeff_ne_top ϖ hϖ e he q hq y ab' hb' haby hy)
  obtain ⟨N₃, K₃⟩ := exists_forall_factorial_dvd_sInf_dominantIndices_mem_succ v hv0 (q * e) hqe ab'' hb''
    (exists_nfCoeff_ne_top ϖ hϖ e he q hq (x * y) ab'' hb'' habxy hxy)
  set r := Nat.factorial (N₁ + N₂ + N₃) with hrdef
  have hr : 1 ≤ r := Nat.factorial_pos _
  obtain ⟨K₁b, -⟩ := K₁ r hr (Nat.factorial_dvd_factorial (by omega))
  obtain ⟨K₂b, -⟩ := K₂ r hr (Nat.factorial_dvd_factorial (by omega))
  obtain ⟨K₃b, -⟩ := K₃ r hr (Nat.factorial_dvd_factorial (by omega))

  have hfun : (fun w : W => (r : ℕ∞) * v w) = fun w => ((r * q : ℕ) : ℕ∞) * IsDiscreteValuationRing.addVal W w :=
    scale_scale_fun q r
  have hE : r * (q * e) = (r * q) * e := by ring
  have hQ : 1 ≤ r * q := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hSE : r * p + 1 ≤ (r * q) * e := by nlinarith
  have hSE' : r * p ≤ (r * q) * e := by omega

  have P₁b := K₁b (r * p) (by rw [hE]; exact hSE)
  have P₂b := K₂b (r * p) (by rw [hE]; exact hSE)
  have P₃b := K₃b (r * p) (by rw [hE]; exact hSE)
  rw [hfun, hE] at P₁b P₂b P₃b

  have Dx := gaussOrder_succ_sub_eq_sInf_dominantIndices ϖ hϖ e he (r * q) hQ x hx ab hb habx (r * p) hSE P₁b
  have Dy := gaussOrder_succ_sub_eq_sInf_dominantIndices ϖ hϖ e he (r * q) hQ y hy ab' hb' haby (r * p) hSE P₂b
  have Dxy := gaussOrder_succ_sub_eq_sInf_dominantIndices ϖ hϖ e he (r * q) hQ (x * y) hxy ab'' hb'' habxy
    (r * p) hSE P₃b

  have G0 := gaussOrder_mul_scale ϖ hϖ e he (r * q) hQ x y (r * p) hSE'
  have G1 := gaussOrder_mul_scale ϖ hϖ e he (r * q) hQ x y (r * p + 1) hSE
  have fx := fun t ht => gaussOrder_scale_lt_top ϖ hϖ e he (r * q) hQ x ab hb habx hx t ht
  have fy := fun t ht => gaussOrder_scale_lt_top ϖ hϖ e he (r * q) hQ y ab' hb' haby hy t ht
  rw [G1, G0, toNat_add_of_lt_top (fx _ hSE) (fy _ hSE), toNat_add_of_lt_top (fx _ hSE') (fy _ hSE')] at Dxy

  have Sc : ∀ ab₀ : PowerSeries W × PowerSeries W,
      dominantIndices (fun w => ((r * q : ℕ) : ℕ∞) * IsDiscreteValuationRing.addVal W w) ((r * q) * e) (r * p) ab₀ =
        dominantIndices v (q * e) p ab₀ := by
    intro ab₀
    rw [← hfun, ← hE]
    exact dominantIndices_scale v (q * e) p r hr ab₀
  rw [Sc] at Dx Dy Dxy
  rw [← Dxy, ← Dx, ← Dy]; ring

theorem sSup_dominantIndices_normalForm_mul
    (ϖ : W) (hϖ : Irreducible ϖ) (e : ℕ) (he : 1 ≤ e) (q : ℕ) (hq : 1 ≤ q)
    (x : UVCrossingModel W (ϖ ^ e)) (hx : x ≠ 0)
    (ab : PowerSeries W × PowerSeries W) (hb : PowerSeries.constantCoeff ab.2 = 0)
    (habx : mk (ϖ ^ e) (inU ab.1 + inV ab.2) = x)
    (y : UVCrossingModel W (ϖ ^ e)) (hy : y ≠ 0)
    (ab' : PowerSeries W × PowerSeries W) (hb' : PowerSeries.constantCoeff ab'.2 = 0)
    (haby : mk (ϖ ^ e) (inU ab'.1 + inV ab'.2) = y)
    (ab'' : PowerSeries W × PowerSeries W) (hb'' : PowerSeries.constantCoeff ab''.2 = 0)
    (habxy : mk (ϖ ^ e) (inU ab''.1 + inV ab''.2) = x * y)
    (p : ℕ) (hp1 : 1 ≤ p) (hpe : p ≤ q * e) :
    sSup (dominantIndices (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (q * e) p ab'') =
      sSup (dominantIndices (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (q * e) p ab) +
        sSup (dominantIndices (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (q * e) p ab') := by
  classical
  set v : W → ℕ∞ := fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w with hvdef
  have hv0 : v 0 = ⊤ := by
    simp only [hvdef, AddValuation.map_zero]
    exact WithTop.mul_top (Nat.cast_ne_zero.mpr (by omega))
  haveI : IsDomain (UVCrossingModel W (ϖ ^ e)) :=
    (ModularCurve.UVCrossingModel.isIntegrallyClosed_of_uniformizer_pow_of_isAdicComplete ϖ hϖ e he).1
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  have hqe : 1 ≤ q * e := by omega
  obtain ⟨N₁, K₁⟩ := exists_forall_factorial_dvd_sInf_dominantIndices_mem_succ v hv0 (q * e) hqe ab hb
    (exists_nfCoeff_ne_top ϖ hϖ e he q hq x ab hb habx hx)
  obtain ⟨N₂, K₂⟩ := exists_forall_factorial_dvd_sInf_dominantIndices_mem_succ v hv0 (q * e) hqe ab' hb'
    (exists_nfCoeff_ne_top ϖ hϖ e he q hq y ab' hb' haby hy)
  obtain ⟨N₃, K₃⟩ := exists_forall_factorial_dvd_sInf_dominantIndices_mem_succ v hv0 (q * e) hqe ab'' hb''
    (exists_nfCoeff_ne_top ϖ hϖ e he q hq (x * y) ab'' hb'' habxy hxy)
  set r := Nat.factorial (N₁ + N₂ + N₃) with hrdef
  have hr : 1 ≤ r := Nat.factorial_pos _
  obtain ⟨-, K₁t⟩ := K₁ r hr (Nat.factorial_dvd_factorial (by omega))
  obtain ⟨-, K₂t⟩ := K₂ r hr (Nat.factorial_dvd_factorial (by omega))
  obtain ⟨-, K₃t⟩ := K₃ r hr (Nat.factorial_dvd_factorial (by omega))
  have hfun : (fun w : W => (r : ℕ∞) * v w) = fun w => ((r * q : ℕ) : ℕ∞) * IsDiscreteValuationRing.addVal W w :=
    scale_scale_fun q r
  have hE : r * (q * e) = (r * q) * e := by ring
  have hQ : 1 ≤ r * q := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hS1 : 1 ≤ r * p := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hSE' : r * p ≤ (r * q) * e := by nlinarith
  have P₁t := K₁t (r * p) hS1 (by rw [hE]; exact hSE')
  have P₂t := K₂t (r * p) hS1 (by rw [hE]; exact hSE')
  have P₃t := K₃t (r * p) hS1 (by rw [hE]; exact hSE')
  rw [hfun, hE] at P₁t P₂t P₃t
  have Ux := gaussOrder_sub_pred_eq_sSup_dominantIndices ϖ hϖ e he (r * q) hQ x hx ab hb habx (r * p) hS1 hSE' P₁t
  have Uy := gaussOrder_sub_pred_eq_sSup_dominantIndices ϖ hϖ e he (r * q) hQ y hy ab' hb' haby (r * p) hS1 hSE' P₂t
  have Uxy := gaussOrder_sub_pred_eq_sSup_dominantIndices ϖ hϖ e he (r * q) hQ (x * y) hxy ab'' hb'' habxy
    (r * p) hS1 hSE' P₃t
  have G0 := gaussOrder_mul_scale ϖ hϖ e he (r * q) hQ x y (r * p) hSE'
  have Gm := gaussOrder_mul_scale ϖ hϖ e he (r * q) hQ x y (r * p - 1) (by omega)
  have fx := fun t ht => gaussOrder_scale_lt_top ϖ hϖ e he (r * q) hQ x ab hb habx hx t ht
  have fy := fun t ht => gaussOrder_scale_lt_top ϖ hϖ e he (r * q) hQ y ab' hb' haby hy t ht
  rw [G0, Gm, toNat_add_of_lt_top (fx _ hSE') (fy _ hSE'), toNat_add_of_lt_top (fx _ (by omega)) (fy _ (by omega))]
    at Uxy
  have Sc : ∀ ab₀ : PowerSeries W × PowerSeries W,
      dominantIndices (fun w => ((r * q : ℕ) : ℕ∞) * IsDiscreteValuationRing.addVal W w) ((r * q) * e) (r * p) ab₀ =
        dominantIndices v (q * e) p ab₀ := by
    intro ab₀
    rw [← hfun, ← hE]
    exact dominantIndices_scale v (q * e) p r hr ab₀
  rw [Sc] at Ux Uy Uxy
  rw [← Uxy, ← Ux, ← Uy]; ring

theorem circleIndexDrop_normalForm_mul
    (ϖ : W) (hϖ : Irreducible ϖ) (e : ℕ) (he : 1 ≤ e) (q : ℕ) (hq : 1 ≤ q)
    (x : UVCrossingModel W (ϖ ^ e)) (hx : x ≠ 0)
    (ab : PowerSeries W × PowerSeries W) (hb : PowerSeries.constantCoeff ab.2 = 0)
    (habx : mk (ϖ ^ e) (inU ab.1 + inV ab.2) = x)
    (y : UVCrossingModel W (ϖ ^ e)) (hy : y ≠ 0)
    (ab' : PowerSeries W × PowerSeries W) (hb' : PowerSeries.constantCoeff ab'.2 = 0)
    (haby : mk (ϖ ^ e) (inU ab'.1 + inV ab'.2) = y)
    (ab'' : PowerSeries W × PowerSeries W) (hb'' : PowerSeries.constantCoeff ab''.2 = 0)
    (habxy : mk (ϖ ^ e) (inU ab''.1 + inV ab''.2) = x * y)
    (p : ℕ) (hp1 : 1 ≤ p) (hpe : p + 1 ≤ q * e) :
    circleIndexDrop (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (q * e) p ab'' =
      circleIndexDrop (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (q * e) p ab +
        circleIndexDrop (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (q * e) p ab' := by
  have hI := sInf_dominantIndices_normalForm_mul ϖ hϖ e he q hq x hx ab hb habx y hy ab' hb' haby ab'' hb'' habxy p hpe
  have hS := sSup_dominantIndices_normalForm_mul ϖ hϖ e he q hq x hx ab hb habx y hy ab' hb' haby ab'' hb'' habxy p hp1
    (by omega)

  have hle : ∀ (z : UVCrossingModel W (ϖ ^ e)) (abz : PowerSeries W × PowerSeries W),
      PowerSeries.constantCoeff abz.2 = 0 → mk (ϖ ^ e) (inU abz.1 + inV abz.2) = z → z ≠ 0 →
      sInf (dominantIndices (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (q * e) p abz) ≤
        sSup (dominantIndices (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (q * e) p abz) := by
    intro z abz hbz habz hz
    have hfin := SlopeLawSol.iInf_termOrder_lt_top (SlopeLawSol.vq W q) (SlopeLawSol.vq_eq_top q) (ϖ ^ e) (q * e) p
      abz hbz (by rw [habz]; exact hz)
    exact le_csSup
      (SlopeLawSol.dominantIndices_bddAbove (SlopeLawSol.vq W q) (SlopeLawSol.vq_zero q hq) (q * e) p (by omega) abz
        hbz hfin)
      (Int.csInf_mem
        (SlopeLawSol.dominantIndices_nonempty (SlopeLawSol.vq W q) (SlopeLawSol.vq_zero q hq) (q * e) p abz hbz)
        (SlopeLawSol.dominantIndices_bddBelow (SlopeLawSol.vq W q) (SlopeLawSol.vq_zero q hq) (q * e) p (by omega) abz
          hbz hfin))
  have hx' := hle x ab hb habx hx
  have hy' := hle y ab' hb' haby hy
  unfold circleIndexDrop
  rw [hI, hS]
  obtain ⟨dx, hdx⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hx')
  obtain ⟨dy, hdy⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hy')
  have hsum : sSup (dominantIndices (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (q * e) p ab) +
        sSup (dominantIndices (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (q * e) p ab') -
      (sInf (dominantIndices (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (q * e) p ab) +
        sInf (dominantIndices (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (q * e) p ab')) =
      ((dx + dy : ℕ) : ℤ) := by
    push_cast
    linear_combination hdx + hdy
  rw [hsum, hdx, hdy, Int.toNat_natCast, Int.toNat_natCast, Int.toNat_natCast]

end GaussProd
p2m_reactivate "P2MW.S_ModularCurve_UVCrossingModel_sInf_dominantIndices_mul_and_sSup_dominantIndices_mul.SlopeLawSol"
end P1Win
p2m_reactivate "P2MW.S_ModularCurve_UVCrossingModel_sInf_dominantIndices_mul_and_sSup_dominantIndices_mul.SlopeLawSol"

theorem solution
    {W : Type u} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [IsAdicComplete (maximalIdeal W) W]
    (ϖ : W) (hϖ : Irreducible ϖ) (e : ℕ) (he : 1 ≤ e) (q : ℕ) (hq : 1 ≤ q)
    (x : UVCrossingModel W (ϖ ^ e)) (hx : x ≠ 0)
    (ab : PowerSeries W × PowerSeries W) (hb : PowerSeries.constantCoeff ab.2 = 0)
    (habx : mk (ϖ ^ e) (inU ab.1 + inV ab.2) = x)
    (y : UVCrossingModel W (ϖ ^ e)) (hy : y ≠ 0)
    (ab' : PowerSeries W × PowerSeries W) (hb' : PowerSeries.constantCoeff ab'.2 = 0)
    (haby : mk (ϖ ^ e) (inU ab'.1 + inV ab'.2) = y)
    (ab'' : PowerSeries W × PowerSeries W) (hb'' : PowerSeries.constantCoeff ab''.2 = 0)
    (habxy : mk (ϖ ^ e) (inU ab''.1 + inV ab''.2) = x * y) (p : ℕ) :
    (p + 1 ≤ q * e →
      sInf (dominantIndices (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (q * e) p ab'') =
        sInf (dominantIndices (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (q * e) p ab) +
          sInf (dominantIndices (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (q * e) p ab')) ∧
    (1 ≤ p → p ≤ q * e →
      sSup (dominantIndices (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (q * e) p ab'') =
        sSup (dominantIndices (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (q * e) p ab) +
          sSup (dominantIndices (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (q * e) p ab')) := by
  exact ⟨fun hpe => P1Win.sInf_dominantIndices_normalForm_mul ϖ hϖ e he q hq x hx ab hb habx y hy ab' hb' haby ab''
      hb'' habxy p hpe,
    fun hp1 hpe => P1Win.sSup_dominantIndices_normalForm_mul ϖ hϖ e he q hq x hx ab hb habx y hy ab' hb' haby ab''
      hb'' habxy p hp1 hpe⟩

end S_ModularCurve_UVCrossingModel_sInf_dominantIndices_mul_and_sSup_dominantIndices_mul
end P2MW
export P2MW.S_ModularCurve_UVCrossingModel_sInf_dominantIndices_mul_and_sSup_dominantIndices_mul (solution)
