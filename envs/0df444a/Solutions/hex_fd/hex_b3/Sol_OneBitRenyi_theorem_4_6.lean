-- Prove2me | solution 1 for OneBitRenyi.theorem_4_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:31:49.508013+00:00
-- url     : https://prove2.me/submissions/45f111f7-856e-4e7b-bd8a-3a93b10de55f

import Mathlib
import Definitions.hex_ef.hex_7b.Def_OneBitRenyi_Renyi
import Definitions.hex_fd.hex_e1.Def_OneBitRenyi_Channel
import Definitions.hex_b9.hex_dd.Def_OneBitRenyi_Radius
import Definitions.hex_26.hex_d3.Def_OneBitRenyi_Model
import Definitions.hex_48.hex_ec.Def_OneBitRenyi_Quotient
import Theorems.hex_83.hex_24.Thm_OneBitRenyi_corollary_4_2
import Theorems.hex_56.hex_b9.Thm_OneBitRenyi_corollary_4_5
import Theorems.hex_d9.hex_ba.Thm_OneBitRenyi_lemma_4_4

open Matrix
open scoped ENNReal ComplexOrder

open OneBitRenyi

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace T46

section transport

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : κ ≃ ι)

lemma enorm_comp (w : ι → ℂ) :
    ‖(WithLp.toLp 2 (w ∘ e) : EuclideanSpace ℂ κ)‖ = ‖(WithLp.toLp 2 w : EuclideanSpace ℂ ι)‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  exact Equiv.sum_comp e (fun i => ‖w i‖ ^ 2)

lemma opNorm_sub_le (M : Matrix ι ι ℂ) : opNorm (M.submatrix e e) ≤ opNorm M := by
  unfold opNorm
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun x => ?_)
  have h1 : Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) (M.submatrix e e) x =
      WithLp.toLp 2 ((M *ᵥ (x.ofLp ∘ e.symm)) ∘ e) := by
    show Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) (M.submatrix e e) (WithLp.toLp 2 x.ofLp) = _
    rw [Matrix.toEuclideanCLM_toLp]
    congr 1
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
    rw [← Equiv.sum_comp e (fun i => M (e k) i * x.ofLp (e.symm i))]
    simp only [Equiv.symm_apply_apply]
  rw [h1, enorm_comp]
  have h2 := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M).le_opNorm (WithLp.toLp 2 (x.ofLp ∘ e.symm))
  rw [Matrix.toEuclideanCLM_toLp] at h2
  refine le_trans h2 (le_of_eq ?_)
  congr 1
  have := enorm_comp e.symm x.ofLp
  rw [this]

lemma opNorm_sub (M : Matrix ι ι ℂ) : opNorm (M.submatrix e e) = opNorm M := by
  apply le_antisymm (opNorm_sub_le e M)
  have := opNorm_sub_le e.symm (M.submatrix e e)
  rw [Matrix.submatrix_submatrix] at this
  simpa using this

lemma renyi_sub (p : ℝ≥0∞) (M : Matrix ι ι ℂ) : renyi p (M.submatrix e e) = renyi p M := by
  have hspec : spec (M.submatrix e e) = spec M := by
    unfold spec
    have : M.submatrix e e = Matrix.reindex e.symm e.symm M := by
      rw [Matrix.reindex_apply]; simp
    rw [this, Matrix.charpoly_reindex]
  unfold renyi
  rw [hspec, Matrix.rank_submatrix, opNorm_sub]

lemma phiW_comp {m : ℕ} (Wc : ι → Matrix (Fin m) (Fin m) ℂ) (X : Matrix (Fin m) (Fin m) ℂ) :
    phiW (Wc ∘ e) X = (phiW Wc X).submatrix e e := by
  unfold phiW
  ext i j
  simp [Fintype.card_congr e]

lemma Hmin_comp {m : ℕ} (Wc : ι → Matrix (Fin m) (Fin m) ℂ) (p : ℝ≥0∞) :
    Hmin p (phiW (Wc ∘ e)) = Hmin p (phiW Wc) := by
  unfold Hmin
  congr 1
  funext ρ
  rw [phiW_comp, renyi_sub]

lemma QW_comp {m : ℕ} (Wc : ι → Matrix (Fin m) (Fin m) ℂ) (A : Matrix ι ι ℂ) :
    QW (Wc ∘ e) (A.submatrix e e) = QW Wc A := by
  unfold QW
  simp only [Matrix.submatrix_apply, Function.comp_apply]
  rw [← Equiv.sum_comp e (fun i => ∑ j, A i j • ((Wc i)ᴴ * Wc j))]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  exact Equiv.sum_comp e (fun j => A (e k) j • ((Wc (e k))ᴴ * Wc j))

lemma adm_sub (A : Matrix ι ι ℂ) (hA : Admissible A) : Admissible (A.submatrix e e) := by
  refine ⟨hA.1.submatrix e, ?_, ?_⟩
  · unfold Matrix.trace
    simp only [Matrix.diag, Matrix.submatrix_apply]
    rw [Equiv.sum_comp e (fun i => A i i)]
    exact hA.2.1
  · unfold hsNorm
    rw [← hA.2.2]
    unfold hsNorm
    congr 1
    simp only [Matrix.submatrix_apply]
    rw [← Equiv.sum_comp e (fun i => ∑ j, ‖A i j‖ ^ 2)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    exact Equiv.sum_comp e (fun j => ‖A (e k) j‖ ^ 2)

lemma GammaK_comp {m : ℕ} (Wc : ι → Matrix (Fin m) (Fin m) ℂ) : GammaK (Wc ∘ e) = GammaK Wc := by
  unfold GammaK
  congr 1
  ext y
  constructor
  · rintro ⟨A', hA', rfl⟩
    refine ⟨A'.submatrix e.symm e.symm, adm_sub e.symm A' hA', ?_⟩
    have h1 : (A'.submatrix e.symm e.symm).submatrix e e = A' := by
      rw [Matrix.submatrix_submatrix]; simp
    show opNorm (QW Wc (A'.submatrix e.symm e.symm)) = opNorm (QW (Wc ∘ e) A')
    rw [← QW_comp e Wc (A'.submatrix e.symm e.symm), h1]
  · rintro ⟨A, hA, rfl⟩
    refine ⟨A.submatrix e e, adm_sub e A hA, ?_⟩
    show opNorm (QW (Wc ∘ e) (A.submatrix e e)) = opNorm (QW Wc A)
    rw [QW_comp]

end transport

lemma cplx_unitary {m : ℕ} (O : Matrix (Fin m) (Fin m) ℝ) (hO : O ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    cplx O ∈ Matrix.unitaryGroup (Fin m) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have h : O * star O = 1 := by
    have := hO
    rwa [Matrix.mem_orthogonalGroup_iff] at this
  have e1 : star (cplx O) = cplx (star O) := by
    unfold cplx
    ext i j
    simp [Matrix.star_apply, Complex.conj_ofReal]
  rw [e1]
  unfold cplx
  have hc : ∀ X : Matrix (Fin m) (Fin m) ℝ, (X.map fun x => (x : ℂ)) = X.map Complex.ofRealHom :=
    fun X => rfl
  rw [hc, hc, ← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _)]

section helpers

lemma spec_diag {n : Type*} [Fintype n] [DecidableEq n] (q : n → ℝ) :
    spec (Matrix.diagonal fun i => (q i : ℂ)) = Finset.univ.val.map q := by
  unfold spec
  rw [Matrix.charpoly_diagonal]
  have : (∏ i, (Polynomial.X - Polynomial.C ((q i : ℂ)))) =
      ((Finset.univ.val.map (fun i => (q i : ℂ))).map (fun a => Polynomial.X - Polynomial.C a)).prod := by
    rw [Multiset.map_map]
    rfl
  rw [this, Polynomial.roots_multiset_prod_X_sub_C, Multiset.map_map]
  congr 1

variable (r d : ℕ)

lemma r_ne (r : ℕ) (hr : 2 ≤ r) : (r : ℝ) ≠ 0 := by
  have : (2 : ℝ) ≤ r := by exact_mod_cast hr
  linarith

lemma K_pos (hr : 2 ≤ r) (hd : 2 ≤ d) : (8 : ℝ) ≤ 2 * r * d := by
  have h1 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  nlinarith

lemma qrK_val : Finset.univ.val.map (qrK r d) =
    ({1 / (2 * r * d : ℝ)} : Multiset ℝ) +
      Multiset.replicate (2 * r * (r - 1) * d ^ 2) (2 / (2 * r * d : ℝ) ^ 2) +
      Multiset.replicate (2 * r * d * (2 * d - 1)) (1 / (2 * r * d : ℝ) ^ 2) := by
  rw [Fin.univ_val_map]
  have : List.ofFn (qrK r d) = qrKList r d := by
    unfold qrK
    exact List.ofFn_get _
  rw [this]
  unfold qrKList
  rw [← Multiset.coe_add, ← Multiset.coe_add, ← Multiset.coe_replicate, ← Multiset.coe_replicate]
  rfl

lemma card_S (hr : 2 ≤ r) (hd : 2 ≤ d) : ((S r d).card : ℝ) = 2 * r * d := by
  obtain ⟨hf1, hfc, -⟩ := OneBitRenyi.lemma_4_4 r d hr hd
  rw [← hfc, hf1, Finset.card_image_of_injective]
  intro a b h
  simpa using h

lemma GammaK_nonneg {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n] (W : ι → Matrix n n ℂ) :
    0 ≤ GammaK W := by
  unfold GammaK
  apply Real.sSup_nonneg
  rintro _ ⟨A, -, rfl⟩
  exact norm_nonneg _

lemma hmin_bounds (hr : 2 ≤ r) (hd : 2 ≤ d) {m : ℕ} (hm : 0 < m)
    (π : G r d →* Matrix.orthogonalGroup (Fin m) ℝ) (C : ℝ)
    (hC : GammaK (fun s : S r d => cplx (π s).1) ≤ C) :
    (∀ p : ℝ≥0∞, p ≤ 2 → Real.log (2 * r * d) - Real.log (aC (2 * r * d) C) ≤
      Hmin p (chanRep (S r d) (fun g => (π g).1))) ∧
    (∀ p : ℝ, 2 ≤ p → Real.log (2 * r * d) - (Real.log (aC (2 * r * d) C) + (p - 2) * Real.log (bC C)) / (p - 1) ≤
      Hmin (ENNReal.ofReal p) (chanRep (S r d) (fun g => (π g).1))) ∧
    Real.log (2 * r * d) - Real.log (bC C) ≤ Hmin ⊤ (chanRep (S r d) (fun g => (π g).1)) := by
  set n := (S r d).card with hn
  have hnR : (n : ℝ) = 2 * r * d := card_S r d hr hd
  have hn0 : 0 < n := by
    have := K_pos r d hr hd
    have : (0 : ℝ) < n := by rw [hnR]; linarith
    exact_mod_cast this
  set e : Fin n ≃ S r d := (S r d).equivFin.symm
  set Wc : S r d → Matrix (Fin m) (Fin m) ℂ := fun s => cplx (π s).1
  have hW : ∀ i, (Wc ∘ e) i ∈ Matrix.unitaryGroup (Fin m) ℂ := fun i => cplx_unitary _ (π _).2
  have hC' : GammaK (Wc ∘ e) ≤ C := by rw [GammaK_comp]; exact hC
  obtain ⟨-, h2, h3, h4⟩ := OneBitRenyi.corollary_4_2 hm hn0 (Wc ∘ e) hW C hC'
  have hch : chanRep (S r d) (fun g => (π g).1) = phiW Wc := rfl
  simp only [hch, Hmin_comp, hnR] at h2 h3 h4 ⊢
  exact ⟨h2, h3, h4⟩

lemma amgm (K r x N2 : ℝ) (hK : 0 < K) (hr : 1 < r) (hN2 : N2 = (r - 1) * K ^ 2 / (2 * r)) :
    alphaR r + ((x - 2) / 4) * Real.log 2 - ((5 * x - 2) / 4) * Real.log K ≤
      Real.log ((1 / K) ^ x + N2 * (2 / K ^ 2) ^ x) := by
  have hr0 : 0 < r := by linarith
  have hN0 : 0 < N2 := by rw [hN2]; apply div_pos; nlinarith [sq_pos_of_pos hK]; linarith
  set u := (1 / K) ^ x with hu
  set v := N2 * (2 / K ^ 2) ^ x with hv
  have hu0 : 0 < u := Real.rpow_pos_of_pos (by positivity) _
  have hv0 : 0 < v := mul_pos hN0 (Real.rpow_pos_of_pos (by positivity) _)
  have hconc := (strictConcaveOn_log_Ioi.concaveOn).2 (Set.mem_Ioi.mpr (by positivity : 0 < 4 * u / 3))
    (Set.mem_Ioi.mpr (by positivity : 0 < 4 * v)) (by norm_num : (0 : ℝ) ≤ 3 / 4)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
  simp only [smul_eq_mul] at hconc
  have hsum : 3 / 4 * (4 * u / 3) + 1 / 4 * (4 * v) = u + v := by ring
  rw [hsum] at hconc
  have lu : Real.log u = -x * Real.log K := by
    rw [hu, Real.log_rpow (by positivity), one_div, Real.log_inv]; ring
  have lv : Real.log v = Real.log N2 + x * (Real.log 2 - 2 * Real.log K) := by
    rw [hv, Real.log_mul hN0.ne' (Real.rpow_pos_of_pos (by positivity) _).ne',
      Real.log_rpow (by positivity), Real.log_div (by norm_num) (by positivity), Real.log_pow]
    push_cast; ring
  have lN : Real.log N2 = Real.log (r - 1) + 2 * Real.log K - Real.log 2 - Real.log r := by
    rw [hN2, Real.log_div (by nlinarith [sq_pos_of_pos hK]) (by linarith),
      Real.log_mul (by linarith) (by positivity), Real.log_pow, Real.log_mul (by norm_num) hr0.ne']
    push_cast; ring
  have l4u : Real.log (4 * u / 3) = Real.log 4 - Real.log 3 + Real.log u := by
    rw [Real.log_div (by positivity) (by norm_num), Real.log_mul (by norm_num) hu0.ne']; ring
  have l4v : Real.log (4 * v) = Real.log 4 + Real.log v := by
    rw [Real.log_mul (by norm_num) hv0.ne']
  have hα : alphaR r = Real.log 4 - 3 / 4 * Real.log 3 +
      1 / 4 * (Real.log 2 + Real.log (r - 1) - Real.log r) := by
    unfold alphaR betaR
    rw [Real.log_div (by nlinarith) hr0.ne', Real.log_mul (by norm_num) (by linarith)]
  rw [l4u, l4v, lu, lv, lN] at hconc
  rw [hα]
  nlinarith [hconc]

lemma renyi_qrK (hr : 2 ≤ r) (hd : 2 ≤ d) (x : ℝ) (hx : 1 < x) :
    renyiProb (ENNReal.ofReal x) (qrK r d) = (1 - x)⁻¹ * Real.log ((1 / (2 * r * d : ℝ)) ^ x +
      ((2 * r * (r - 1) * d ^ 2 : ℕ) : ℝ) * (2 / (2 * r * d : ℝ) ^ 2) ^ x +
      ((2 * r * d * (2 * d - 1) : ℕ) : ℝ) * (1 / (2 * r * d : ℝ) ^ 2) ^ x) := by
  have hK := K_pos r d hr hd
  unfold renyiProb renyi
  have h0 : ENNReal.ofReal x ≠ 0 := by rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
  have h1 : ENNReal.ofReal x ≠ 1 := by rw [ne_eq, ENNReal.ofReal_eq_one]; linarith
  rw [if_neg h0, if_neg h1, if_neg ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by linarith),
    spec_diag, qrK_val]
  have hpos : ∀ a ∈ (({1 / (2 * r * d : ℝ)} : Multiset ℝ) +
      Multiset.replicate (2 * r * (r - 1) * d ^ 2) (2 / (2 * r * d : ℝ) ^ 2) +
      Multiset.replicate (2 * r * d * (2 * d - 1)) (1 / (2 * r * d : ℝ) ^ 2)), 0 < a := by
    intro a ha
    simp only [Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_replicate] at ha
    rcases ha with (h | ⟨-, h⟩) | ⟨-, h⟩ <;> rw [h] <;> positivity
  rw [Multiset.filter_eq_self.mpr hpos]
  rw [Multiset.map_add, Multiset.map_add, Multiset.map_singleton, Multiset.map_replicate,
    Multiset.map_replicate, Multiset.sum_add, Multiset.sum_add, Multiset.sum_singleton,
    Multiset.sum_replicate, Multiset.sum_replicate, nsmul_eq_mul, nsmul_eq_mul]

lemma part1 (hr : 2 ≤ r) (hd : 2 ≤ d) {m : ℕ} (hm : 0 < m)
    (π : G r d →* Matrix.orthogonalGroup (Fin m) ℝ) (C : ℝ)
    (hC : GammaK (fun s : S r d => cplx (π s).1) ≤ C) (p : ℝ≥0∞) :
    deltaCert r (2 * r * d) C ≤ bellGap p (chanRep (S r d) (fun g => (π g).1)) := by
  have hK8 : (8 : ℝ) ≤ 2 * r * d := K_pos r d hr hd
  have hK0 : (0 : ℝ) < 2 * r * d := by linarith
  have hC0 : 0 ≤ C := le_trans (GammaK_nonneg _) hC
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have ha1 : 1 ≤ aC (2 * r * d) C := by
    unfold aC
    have : 0 ≤ C ^ 2 / (2 * r * d) := by positivity
    linarith
  have hb1 : 1 ≤ bC C := by unfold bC; linarith
  have hM0 : 0 < Mrk r (2 * r * d) := by
    unfold Mrk
    have h1 : (1 : ℝ) / 2 ≤ (r + 1) / (2 * r) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    nlinarith
  obtain ⟨hb2, hbx, hbtop⟩ := hmin_bounds r d hr hd hm π C hC
  obtain ⟨hA, -, -, htop⟩ := OneBitRenyi.corollary_4_5 r d hr hd
  have hZ := (hA m hm π).2.2.2
  unfold bellGap deltaCert
  have hD : Dcert r (2 * r * d) C = 2 * Real.log (2 * r * d) - Real.log (Mrk r (2 * r * d)) -
      2 * Real.log (aC (2 * r * d) C) := by
    unfold Dcert
    have ha0 : 0 < aC (2 * r * d) C := by linarith
    have : (1 + C ^ 2 / (2 * r * d : ℝ)) = aC (2 * r * d) C := rfl
    rw [this, Real.log_div (by positivity) (by positivity), Real.log_mul hM0.ne' (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast; ring
  set δ := min (Dcert r (2 * r * d) C) (min (alphaR r - 2 * Real.log (aC (2 * r * d) C))
      (3 / 4 * Real.log (2 * r * d) + 1 / 4 * Real.log 2 - 2 * Real.log (bC C))) with hδ
  have hδD : δ ≤ Dcert r (2 * r * d) C := min_le_left _ _
  have hδ2 : δ ≤ alphaR r - 2 * Real.log (aC (2 * r * d) C) :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ3 : δ ≤ 3 / 4 * Real.log (2 * r * d) + 1 / 4 * Real.log 2 - 2 * Real.log (bC C) :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have hl2K : Real.log 2 ≤ Real.log (2 * r * d) := Real.log_le_log (by norm_num) (by linarith)
  by_cases hp2 : p ≤ 2
  · have h1 := hb2 p hp2
    have h2 := (hZ p).1.trans (hZ p).2
    linarith
  · push Not at hp2
    by_cases htp : p = ⊤
    · subst htp
      have h2 := (hZ ⊤).1
      rw [htop] at h2
      linarith
    · set x := p.toReal with hxdef
      have hx2 : 2 < x := by
        have := (ENNReal.toReal_lt_toReal (by simp) htp).mpr hp2
        simpa using this
      have hpx : p = ENNReal.ofReal x := (ENNReal.ofReal_toReal htp).symm
      have h1 := hbx x hx2.le
      rw [← hpx] at h1
      have h2 := (hZ p).1
      rw [hpx, renyi_qrK r d hr hd x (by linarith), ← hpx] at h2
      set K : ℝ := 2 * r * d with hKdef
      set N2 : ℝ := ((2 * r * (r - 1) * d ^ 2 : ℕ) : ℝ) with hN2def
      set N1 : ℝ := ((2 * r * d * (2 * d - 1) : ℕ) : ℝ) with hN1def
      set u := (1 / K) ^ x with hu
      set v := N2 * (2 / K ^ 2) ^ x with hv
      set w := N1 * (1 / K ^ 2) ^ x with hw
      have hN2 : N2 = (r - 1) * K ^ 2 / (2 * r) := by
        rw [hN2def, hKdef]
        push_cast [Nat.cast_sub (by omega : 1 ≤ r)]
        field_simp
      have hN2pos : 0 < N2 := by
        rw [hN2]
        apply div_pos _ (by positivity)
        have : (0 : ℝ) < r - 1 := by linarith
        positivity
      have hu0 : 0 < u := Real.rpow_pos_of_pos (by positivity) _
      have hv0 : 0 < v := mul_pos hN2pos (Real.rpow_pos_of_pos (by positivity) _)
      have hw0 : 0 ≤ w := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by positivity) _)
      have hlog : Real.log (u + v) ≤ Real.log (u + v + w) := Real.log_le_log (by linarith) (by linarith)
      have hAM := amgm K r x N2 hK0 (by linarith) hN2
      set B := alphaR r + ((x - 2) / 4) * Real.log 2 - ((5 * x - 2) / 4) * Real.log K with hB
      have hneg : (1 - x)⁻¹ ≤ 0 := by
        apply inv_nonpos.mpr; linarith
      have h3 : (1 - x)⁻¹ * Real.log (u + v + w) ≤ (1 - x)⁻¹ * B :=
        mul_le_mul_of_nonpos_left (le_trans hAM hlog) hneg
      have hx1 : (0 : ℝ) < x - 1 := by linarith
      set la := Real.log (aC K C)
      set lb := Real.log (bC C)
      set lK := Real.log K
      set l2 := Real.log 2
      have key : 2 * (lK - (la + (x - 2) * lb) / (x - 1)) - (1 - x)⁻¹ * B =
          ((alphaR r - 2 * la) + (x - 2) * (3 / 4 * lK + 1 / 4 * l2 - 2 * lb)) / (x - 1) := by
        have e2 : (1 - x)⁻¹ = -(1 / (x - 1)) := by
          rw [show 1 - x = -(x - 1) by ring, inv_neg, one_div]
        rw [e2, hB]
        field_simp
        ring
      have hfin : δ ≤ ((alphaR r - 2 * la) + (x - 2) * (3 / 4 * lK + 1 / 4 * l2 - 2 * lb)) / (x - 1) := by
        rw [le_div_iff₀ hx1]
        have := mul_le_mul_of_nonneg_left hδ3 (by linarith : (0 : ℝ) ≤ x - 2)
        nlinarith
      linarith

lemma bell_density (m : ℕ) (hm : 0 < m) : IsDensity (pureState (bellVec (Fin m))) := by
  refine ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
  unfold pureState bellVec
  simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply]
  rw [Fintype.sum_prod_type]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have e : ∀ a : Fin m, ∑ c : Fin m, (if a = c then (((Real.sqrt (Fintype.card (Fin m)) : ℝ) : ℂ))⁻¹ else 0) *
      star (if a = c then (((Real.sqrt (Fintype.card (Fin m)) : ℝ) : ℂ))⁻¹ else 0) = ((m : ℂ))⁻¹ := by
    intro a
    rw [Finset.sum_eq_single a]
    · simp only [if_true, star_inv₀, Complex.star_def, Complex.conj_ofReal, Fintype.card_fin]
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hm'.le]
      push_cast; rfl
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl (fun a _ => e a), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp

lemma part2 (hr : 2 ≤ r) (hd : 2 ≤ d) {m : ℕ} (hm : 0 < m)
    (π : G r d →* Matrix.orthogonalGroup (Fin m) ℝ) (C : ℝ)
    (hC : GammaK (fun s : S r d => cplx (π s).1) ≤ C) (hδ : 0 < deltaCert r (2 * r * d) C)
    (p : ℝ≥0∞) :
    0 < 2 * Hmin p (chanRep (S r d) (fun g => (π g).1)) -
      Hmin p (tensorMap (chanRep (S r d) (fun g => (π g).1)) (chanRep (S r d) (fun g => (π g).1))) := by
  set Φ := chanRep (S r d) (fun g => (π g).1) with hΦ
  by_cases hB : BddBelow (Set.range (fun ρ : {ρ : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ // IsDensity ρ} =>
      renyi p (tensorMap Φ Φ ρ.1)))
  · have hle : Hmin p (tensorMap Φ Φ) ≤ renyi p (Zmat Φ) :=
      ciInf_le hB ⟨pureState (bellVec (Fin m)), bell_density m hm⟩
    have h1 := part1 r d hr hd hm π C hC p
    unfold bellGap at h1
    linarith
  · have h0 : Hmin p (tensorMap Φ Φ) = 0 := Real.iInf_of_not_bddBelow hB
    rw [h0, sub_zero]
    have hK8 : (8 : ℝ) ≤ 2 * r * d := K_pos r d hr hd
    have hK0 : (0 : ℝ) < 2 * r * d := by linarith
    have hC0 : 0 ≤ C := le_trans (GammaK_nonneg _) hC
    have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have ha1 : 1 ≤ aC (2 * r * d) C := by
      unfold aC
      have : 0 ≤ C ^ 2 / (2 * r * d) := by positivity
      linarith
    have hb1 : 1 ≤ bC C := by unfold bC; linarith
    have hM1 : 1 ≤ Mrk r (2 * r * d) := by
      unfold Mrk
      have h1 : (1 : ℝ) / 2 ≤ (r + 1) / (2 * r) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith
      nlinarith
    have hD : Dcert r (2 * r * d) C = 2 * Real.log (2 * r * d) - Real.log (Mrk r (2 * r * d)) -
        2 * Real.log (aC (2 * r * d) C) := by
      unfold Dcert
      have ha0 : 0 < aC (2 * r * d) C := by linarith
      have : (1 + C ^ 2 / (2 * r * d : ℝ)) = aC (2 * r * d) C := rfl
      rw [this, Real.log_div (by positivity) (by positivity), Real.log_mul (by linarith) (by positivity),
        Real.log_pow, Real.log_pow]
      push_cast; ring
    have hlM : 0 ≤ Real.log (Mrk r (2 * r * d)) := Real.log_nonneg hM1
    have hla0 : 0 ≤ Real.log (aC (2 * r * d) C) := Real.log_nonneg ha1
    have hlb0 : 0 ≤ Real.log (bC C) := Real.log_nonneg hb1
    have hl2K : Real.log 2 ≤ Real.log (2 * r * d) := Real.log_le_log (by norm_num) (by linarith)
    have hδD : deltaCert r (2 * r * d) C ≤ Dcert r (2 * r * d) C := min_le_left _ _
    have hδ3 : deltaCert r (2 * r * d) C ≤
        3 / 4 * Real.log (2 * r * d) + 1 / 4 * Real.log 2 - 2 * Real.log (bC C) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have hla : Real.log (aC (2 * r * d) C) < Real.log (2 * r * d) := by linarith
    have hlb : Real.log (bC C) < Real.log (2 * r * d) := by linarith
    obtain ⟨hb2, hbx, hbtop⟩ := hmin_bounds r d hr hd hm π C hC
    by_cases hp2 : p ≤ 2
    · have := hb2 p hp2
      linarith
    · push Not at hp2
      by_cases htp : p = ⊤
      · subst htp
        linarith
      · set x := p.toReal with hxdef
        have hx2 : 2 < x := by
          have := (ENNReal.toReal_lt_toReal (by simp) htp).mpr hp2
          simpa using this
        have hpx : p = ENNReal.ofReal x := (ENNReal.ofReal_toReal htp).symm
        have h1 := hbx x hx2.le
        rw [← hpx] at h1
        have hx1 : (0 : ℝ) < x - 1 := by linarith
        have hq : (Real.log (aC (2 * r * d) C) + (x - 2) * Real.log (bC C)) / (x - 1) <
            Real.log (2 * r * d) := by
          rw [div_lt_iff₀ hx1]
          have := mul_le_mul_of_nonneg_left hlb.le (by linarith : (0 : ℝ) ≤ x - 2)
          nlinarith
        linarith

end helpers

end T46

open T46 in
/-- **Theorem 4.6** (all-order finite-dimensional criterion), arXiv:2609.18747v1, pp. 15–16. Let
`π : G_{r,d} → O(m)` be a real orthogonal representation whose branch tuple `W = (π(s))_{s ∈ S}`
satisfies `Γ_K(W) ≤ C`. With `a = 1 + C²/K`, `b = 1 + C`, `β_r = 2(r−1)/r`,
`α_r = log 4 − (3/4) log 3 + (1/4) log β_r` (48) and
`δ_{r,K,C} = min {D_{r,K,C}, α_r − 2 log a, (3/4) log K + (1/4) log 2 − 2 log b}` (49):
`inf_{p ∈ [0,∞]} Δ^Ω_p(Φ_π) ≥ δ_{r,K,C}` (50). In particular, if `δ_{r,K,C} > 0` then
`2 H_{min,p}(Φ_π) − H_{min,p}(Φ_π^{⊗2}) > 0` for every `p ∈ [0, ∞]`. -/
theorem solution (r d : ℕ) (hr : 2 ≤ r) (hd : 2 ≤ d) {m : ℕ} (hm : 0 < m)
    (π : G r d →* Matrix.orthogonalGroup (Fin m) ℝ) (C : ℝ)
    (hC : GammaK (fun s : S r d => cplx (π s).1) ≤ C) :
    let Φ := chanRep (S r d) (fun g => (π g).1)
    let K : ℝ := 2 * r * d
    (∀ p : ℝ≥0∞, deltaCert r K C ≤ bellGap p Φ) ∧
    (0 < deltaCert r K C → ∀ p : ℝ≥0∞, 0 < 2 * Hmin p Φ - Hmin p (tensorMap Φ Φ)) := by
  intro Φ K
  exact ⟨part1 r d hr hd hm π C hC, fun hδ p => part2 r d hr hd hm π C hC hδ p⟩
