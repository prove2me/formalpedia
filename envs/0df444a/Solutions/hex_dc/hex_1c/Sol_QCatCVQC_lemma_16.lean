-- Prove2me | solution 1 for QCatCVQC.lemma_16
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:04:57.543571+00:00
-- url     : https://prove2.me/submissions/a998ff5e-1074-419c-8616-4682a2d498ce

import Mathlib
import Definitions.hex_e8.hex_02.Def_QCatCVQC_Repair_Defs
import Theorems.hex_dc.hex_da.Thm_QCatCVQC_claim_8

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

open QCatCVQC
open QAlgorithms.Complexity QiOPoQ QAdvFew.PoQOracle

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace L16Aux

variable {S : Type} [Fintype S] [DecidableEq S]
/-- `⟨x, y⟩`. -/
def ip (x y : S → ℂ) : ℂ := star x ⬝ᵥ y

lemma ip_mulVec {T : Type} [Fintype T] (x : S → ℂ) (y : T → ℂ) (M : Matrix S T ℂ) :
    ip x (M *ᵥ y) = ip (Mᴴ *ᵥ x) y := by
  simp only [ip, Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]

lemma ip_add_left (x x' y : S → ℂ) : ip (x + x') y = ip x y + ip x' y := by
  simp [ip, star_add, add_dotProduct]

lemma ip_add_right (x y y' : S → ℂ) : ip x (y + y') = ip x y + ip x y' := by
  simp [ip, dotProduct_add]

lemma ip_sub_left (x x' y : S → ℂ) : ip (x - x') y = ip x y - ip x' y := by
  simp [ip, star_sub, sub_dotProduct]

lemma ip_sub_right (x y y' : S → ℂ) : ip x (y - y') = ip x y - ip x y' := by
  simp [ip, dotProduct_sub]

lemma ip_smul_left (c : ℂ) (x y : S → ℂ) : ip (c • x) y = star c * ip x y := by
  simp [ip, star_smul, smul_dotProduct]

lemma ip_smul_right (c : ℂ) (x y : S → ℂ) : ip x (c • y) = c * ip x y := by
  simp [ip, dotProduct_smul]

lemma ip_conj (x y : S → ℂ) : ip y x = star (ip x y) := by
  simp only [ip]
  rw [← Matrix.star_dotProduct_star, star_star, dotProduct_comm]

/-- squared norm -/
def nsq (x : S → ℂ) : ℝ := (ip x x).re

lemma ip_sum_left {J : Type} [Fintype J] (x : J → S → ℂ) (y : S → ℂ) :
    ip (∑ j, x j) y = ∑ j, ip (x j) y := by
  simp only [ip, star_sum, sum_dotProduct]

lemma ip_sum_right {J : Type} [Fintype J] (x : S → ℂ) (y : J → S → ℂ) :
    ip x (∑ j, y j) = ∑ j, ip x (y j) := by
  simp only [ip, dotProduct_sum]

lemma proj_mulVec {α : Type} [Fintype α] (u x : α → ℂ) : proj u *ᵥ x = ip u x • u := by
  ext i
  simp only [proj, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, ip, Pi.smul_apply,
    smul_eq_mul, Pi.star_apply]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro j _
  ring


section Inst

variable (V : BinAlg)

/-- `emb w`: the memory string with `w` on the first `h` wires and `0` elsewhere. -/
def emb (w : QCatCVQC.Bits V.h) : QCatCVQC.Bits V.m := fun u => if hu : u.val < V.h then w ⟨u.val, hu⟩ else false

lemma J_apply (y : QCatCVQC.Bits V.m) (w : QCatCVQC.Bits V.h) :
    placeEmbed V.m 0 V.h y w = if y = emb V w then 1 else 0 := by
  simp only [placeEmbed, Matrix.of_apply]
  congr 1
  apply propext
  constructor
  · intro hy
    funext u
    simp only [emb]
    split_ifs with hu
    · exact (hy u).1 ⟨u.val, hu⟩ (by simp)
    · exact (hy u).2 (Or.inr (by omega))
  · intro hy u
    subst hy
    refine ⟨fun t ht => ?_, fun hu => ?_⟩
    · simp only [emb, zero_add] at ht ⊢
      rw [dif_pos (by omega)]
      congr 1; exact Fin.ext ht
    · rcases hu with hu | hu
      · omega
      · simp only [emb]; rw [dif_neg (by omega)]

lemma emb_inj (hV : V.h ≤ V.m) {w w' : QCatCVQC.Bits V.h} (h : emb V w = emb V w') : w = w' := by
  funext t
  have := congrFun h ⟨t.val, by omega⟩
  simpa [emb, t.2] using this

lemma J_iso (hV : V.h ≤ V.m) :
    (placeEmbed V.m 0 V.h)ᴴ * placeEmbed V.m 0 V.h = 1 := by
  ext w w'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, J_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (emb V w)]
  · simp only [if_true, star_one, one_mul]
    by_cases hw : w = w'
    · subst hw; simp
    · rw [if_neg (fun e => hw (emb_inj V hV e)), if_neg hw]
  · intro y _ hy; simp [hy]
  · simp

lemma ip_J (hV : V.Valid) (x y : QCatCVQC.Bits V.h → ℂ) :
    ip (placeEmbed V.m 0 V.h *ᵥ x) (placeEmbed V.m 0 V.h *ᵥ y) = ip x y := by
  rw [ip_mulVec, Matrix.mulVec_mulVec, J_iso V hV.2.2, Matrix.one_mulVec]

lemma nsq_nonneg' {α : Type} [Fintype α] (x : α → ℂ) : 0 ≤ nsq x := by
  simp only [nsq, ip, dotProduct, Pi.star_apply, Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [Complex.star_def, mul_comm, Complex.mul_conj']
  norm_cast
  positivity

lemma nsq_proj_le {α : Type} [Fintype α] [DecidableEq α] (P : Matrix α α ℂ) (hP : IsProjector P)
    (y : α → ℂ) : nsq (P *ᵥ y) ≤ nsq y := by
  have hsplit : y = P *ᵥ y + (1 - P) *ᵥ y := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
  have horth : ip (P *ᵥ y) ((1 - P) *ᵥ y) = 0 := by
    rw [ip_mulVec, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.1, Matrix.mulVec_mulVec,
      Matrix.sub_mul, Matrix.one_mul, hP.2, sub_self, Matrix.zero_mulVec]
    simp [ip]
  have horth' : ip ((1 - P) *ᵥ y) (P *ᵥ y) = 0 := by rw [ip_conj, horth, star_zero]
  have e : nsq y = nsq (P *ᵥ y) + nsq ((1 - P) *ᵥ y) := by
    conv_lhs => rw [hsplit]
    simp only [nsq, ip_add_left, ip_add_right, horth, horth', add_zero, zero_add, Complex.add_re]
  rw [e]
  linarith [nsq_nonneg' ((1 - P) *ᵥ y)]

lemma eig_range (hV : V.Valid) (ψ : QCatCVQC.Bits V.h → ℂ) (hψ : ip ψ ψ = 1) (e : ℝ)
    (heig : V.op *ᵥ ψ = (e : ℂ) • ψ) : 0 ≤ e ∧ e ≤ 1 := by
  set M := V.Pacc * V.U * placeEmbed V.m 0 V.h with hM
  have hop : V.op = Mᴴ * M := by
    simp only [hM, BinAlg.op, Matrix.conjTranspose_mul, hV.2.1.1, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V.Pacc V.Pacc, hV.2.1.2]
  have he : (e : ℂ) = ip (M *ᵥ ψ) (M *ᵥ ψ) := by
    have : ip ψ (V.op *ᵥ ψ) = (e : ℂ) := by rw [heig, ip_smul_right, hψ, mul_one]
    rw [← this, hop, ← Matrix.mulVec_mulVec, ip_mulVec, Matrix.conjTranspose_conjTranspose]
  have hre : e = nsq (M *ᵥ ψ) := by
    simp only [nsq]; rw [← he]; simp
  refine ⟨by rw [hre]; exact nsq_nonneg' _, ?_⟩
  rw [hre]
  have h1 : M *ᵥ ψ = V.Pacc *ᵥ (V.U *ᵥ (placeEmbed V.m 0 V.h *ᵥ ψ)) := by
    simp only [hM, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [h1]
  calc nsq (V.Pacc *ᵥ (V.U *ᵥ (placeEmbed V.m 0 V.h *ᵥ ψ)))
      ≤ nsq (V.U *ᵥ (placeEmbed V.m 0 V.h *ᵥ ψ)) := nsq_proj_le _ hV.2.1 _
    _ = nsq (placeEmbed V.m 0 V.h *ᵥ ψ) := by
        simp only [nsq]
        rw [ip_mulVec, Matrix.mulVec_mulVec]
        have hU := hV.1
        rw [Matrix.mem_unitaryGroup_iff'] at hU
        rw [show star V.U = V.Uᴴ from rfl] at hU
        rw [hU, Matrix.one_mulVec]
    _ = 1 := by simp only [nsq]; rw [ip_J V hV, hψ]; simp

end Inst

lemma binom_sum_one (n : ℕ) (q : ℝ) :
    ∑ X ∈ Finset.range (n + 1), binomPMF n q X = 1 := by
  have := (add_pow q (1 - q) n).symm
  rw [show q + (1 - q) = 1 by ring, one_pow] at this
  rw [← this]
  apply Finset.sum_congr rfl
  intro X _
  simp only [binomPMF]; ring

lemma binomPMF_nonneg (n : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (X : ℕ) : 0 ≤ binomPMF n q X := by
  unfold binomPMF
  have : 0 ≤ 1 - q := by linarith
  positivity


lemma eig_decomp {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.IsHermitian)
    (φ : n → ℂ) :
    φ = ∑ j, (star (⇑(hA.eigenvectorBasis j) : n → ℂ) ⬝ᵥ φ) • (⇑(hA.eigenvectorBasis j) : n → ℂ) := by
  have h := (hA.eigenvectorBasis).sum_repr' (WithLp.toLp 2 φ)
  have h2 := congrArg (WithLp.ofLp) h
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul] at h2
  conv_lhs => rw [← h2]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

lemma eig_orth {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    OrthonormalFam (fun j => (⇑(hA.eigenvectorBasis j) : n → ℂ)) := by
  intro i j
  have := (orthonormal_iff_ite.mp (hA.eigenvectorBasis).orthonormal) i j
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at this
  exact this

variable (V : BinAlg)

lemma op_herm (hV : V.Valid) : V.op.IsHermitian := by
  set M := V.Pacc * V.U * placeEmbed V.m 0 V.h with hM
  have hop : V.op = Mᴴ * M := by
    simp only [hM, BinAlg.op, Matrix.conjTranspose_mul, hV.2.1.1, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V.Pacc V.Pacc, hV.2.1.2]
  rw [hop]
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

end L16Aux

namespace L16Aux

open Classical in
lemma veProb_fiber (V : BinAlg) (ε δ : ℝ) (ρ : Matrix (QCatCVQC.Bits V.h) (QCatCVQC.Bits V.h) ℂ)
    (E : ℝ → Prop) :
    veProb V ε δ ρ E = ∑ p ∈ Finset.univ.image (veEst (veT ε δ)),
      if E p then veProb V ε δ ρ (fun p' => p' = p) else 0 := by
  unfold veProb
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := Finset.univ.image (veEst (veT ε δ))) (g := veEst (veT ε δ))
    (fun L _ => Finset.mem_image_of_mem _ (Finset.mem_univ L))]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs with hE
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun L _ => ?_
    by_cases hL : veEst (veT ε δ) L = p
    · simp [hL, hE]
    · simp [hL]
  · apply Finset.sum_eq_zero
    intro L hL
    rw [Finset.mem_filter] at hL
    rw [if_neg (by rw [hL.2]; exact hE)]

lemma sum_ite_le (Sset : Finset ℝ) (ps x b : ℝ) (hb : 0 ≤ b) :
    (∑ p ∈ Sset, if ps ≤ p ∧ x = p then b else 0) ≤ if ps ≤ x then b else 0 := by
  have : (∑ p ∈ Sset, if ps ≤ p ∧ x = p then b else 0) =
      ∑ p ∈ Sset, if x = p then (if ps ≤ x then b else 0) else 0 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hxp : x = p
    · subst hxp; simp
    · simp [hxp]
  rw [this, Finset.sum_ite_eq]
  split_ifs <;> linarith

lemma pure_facts (V : BinAlg) (hV : V.Valid) (ε δ : ℝ) (hε : 0 < ε ∧ ε ≤ 1)
    (hδ : 0 < δ ∧ δ ≤ 1) (φ : QCatCVQC.Bits V.h → ℂ) (hφ : IsUnitVec φ) (ps : ℝ) (hps : ps ≤ 1) :
    veProb V ε δ (proj φ) (fun p => ps ≤ p) ≤ 1 ∧
    ps - 3 / 2 * (1 - veProb V ε δ (proj φ) (fun p => ps ≤ p)) ≤ expect V.op φ := by
  classical
  have hH := op_herm V hV
  set ψs : QCatCVQC.Bits V.h → QCatCVQC.Bits V.h → ℂ :=
    fun j => (⇑(hH.eigenvectorBasis j) : QCatCVQC.Bits V.h → ℂ) with hψs
  set e : QCatCVQC.Bits V.h → ℝ := hH.eigenvalues with he
  set α : QCatCVQC.Bits V.h → ℂ := fun j => star (ψs j) ⬝ᵥ φ with hα
  have horth : OrthonormalFam ψs := eig_orth V.op hH
  have heig : ∀ j, V.op *ᵥ ψs j = (e j : ℂ) • ψs j := by
    intro j
    simp only [hψs, he]
    rw [hH.mulVec_eigenvectorBasis]
    ext i
    simp [Complex.real_smul]
  have hφd : φ = ∑ j, α j • ψs j := eig_decomp V.op hH φ
  have hunitj : ∀ j, ip (ψs j) (ψs j) = 1 := by
    intro j; have := horth j j; simpa [ip] using this
  have hφ' : ip φ φ = 1 := hφ
  have hw : ∑ j, ‖α j‖ ^ 2 = 1 := by
    have h1 : ip (∑ j, α j • ψs j) (∑ j, α j • ψs j) = 1 := by rw [← hφd]; exact hφ'
    rw [ip_sum_left] at h1
    simp_rw [ip_sum_right, ip_smul_left, ip_smul_right] at h1
    have h2 : ∀ j, ∑ k, star (α j) * (α k * ip (ψs j) (ψs k)) = star (α j) * α j := by
      intro j
      rw [Finset.sum_eq_single j]
      · rw [hunitj j, mul_one]
      · intro k _ hk
        have := horth j k
        simp only [ip, if_neg (Ne.symm hk)] at this ⊢
        rw [this]; ring
      · simp
    simp_rw [h2] at h1
    have h3 : ∀ j, star (α j) * α j = ((‖α j‖ ^ 2 : ℝ) : ℂ) := by
      intro j; rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
    simp_rw [h3] at h1
    exact_mod_cast h1
  have hexp : expect V.op φ = ∑ j, ‖α j‖ ^ 2 * e j := by
    have hv : V.op *ᵥ φ = ∑ j, (α j * e j) • ψs j := by
      conv_lhs => rw [hφd]
      rw [Matrix.mulVec_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [Matrix.mulVec_smul, heig j, smul_smul]
    have hc : ∀ j, ip φ (ψs j) = star (α j) := by
      intro j
      simp only [hα, ip, dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
      apply Finset.sum_congr rfl; intro i _; ring
    have h1 : ip φ (V.op *ᵥ φ) = ∑ j, ((‖α j‖ ^ 2 * e j : ℝ) : ℂ) := by
      rw [hv, ip_sum_right]
      apply Finset.sum_congr rfl; intro j _
      rw [ip_smul_right, hc j, Complex.star_def,
        show α j * (e j : ℂ) * (starRingEnd ℂ) (α j) = (e j : ℂ) * (α j * (starRingEnd ℂ) (α j))
          by ring, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; ring
    have h2 : expect V.op φ = (ip φ (V.op *ᵥ φ)).re := rfl
    rw [h2, h1, Complex.re_sum]
    simp only [Complex.ofReal_re]
  have he01 : ∀ j, 0 ≤ e j ∧ e j ≤ 1 := fun j => eig_range V hV (ψs j) (hunitj j) (e j) (heig j)
  have hcard : Fintype.card (QCatCVQC.Bits V.h) = 2 ^ V.h := by simp
  obtain ⟨hc8a, hc8b, -, -⟩ := claim_8 V hV ε δ hε hδ (QCatCVQC.Bits V.h) ψs e horth hcard heig
  set t := veT ε δ with ht
  set B : QCatCVQC.Bits V.h → ℕ → ℝ := fun j X => binomPMF (2 * t) (e j / 2 + 1 / 4) X with hBdef
  have hB0 : ∀ j X, 0 ≤ B j X := fun j X =>
    binomPMF_nonneg _ _ (by linarith [(he01 j).1]) (by linarith [(he01 j).2]) X
  have hB1 : ∀ j, ∑ X ∈ Finset.range (2 * t + 1), B j X = 1 := fun j => binom_sum_one _ _
  have hdist : ∀ p, veProb V ε δ (proj φ) (fun p' => p' = p) = ∑ j, ‖α j‖ ^ 2 *
      ∑ X ∈ Finset.range (2 * t + 1), if (X : ℝ) / t - 1 / 2 = p then B j X else 0 := by
    intro p
    have := hc8a α (by rw [← hφd]; exact hφ) p
    rw [← hφd] at this
    exact this
  set r : QCatCVQC.Bits V.h → ℝ := fun j => ∑ X ∈ Finset.range (2 * t + 1),
      if ps ≤ (X : ℝ) / t - 1 / 2 then B j X else 0 with hr
  set R := ∑ j, ‖α j‖ ^ 2 * r j with hR
  have hPR : veProb V ε δ (proj φ) (fun p => ps ≤ p) ≤ R := by
    rw [veProb_fiber]
    simp only [hdist]
    have hG : ∀ p, (if ps ≤ p then ∑ j, ‖α j‖ ^ 2 * ∑ X ∈ Finset.range (2 * t + 1),
        (if (X : ℝ) / t - 1 / 2 = p then B j X else 0) else 0) =
        ∑ j, ‖α j‖ ^ 2 * ∑ X ∈ Finset.range (2 * t + 1),
          (if ps ≤ p ∧ (X : ℝ) / t - 1 / 2 = p then B j X else 0) := by
      intro p
      by_cases hp : ps ≤ p
      · simp only [hp, true_and, if_true]
      · simp [hp]
    simp only [hG]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro j _
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro X _
    exact sum_ite_le _ ps _ _ (hB0 j X)
  have hR1 : R ≤ 1 := by
    calc R ≤ ∑ j, ‖α j‖ ^ 2 * 1 := by
          apply Finset.sum_le_sum; intro j _
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [← hB1 j]
          apply Finset.sum_le_sum; intro X _
          split_ifs
          · exact le_refl _
          · exact hB0 j X
      _ = 1 := by simp [hw]
  have hmark : ∀ j, ps - 3 / 2 + 3 / 2 * r j ≤ e j := by
    intro j
    rw [← hc8b j]
    have hpt : ∀ X ∈ Finset.range (2 * t + 1), (ps - 3 / 2) * B j X +
        3 / 2 * (if ps ≤ (X : ℝ) / t - 1 / 2 then B j X else 0) ≤
        B j X * ((X : ℝ) / t - 1 / 2) := by
      intro X _
      have hx : -(1 / 2 : ℝ) ≤ (X : ℝ) / t - 1 / 2 := by
        have : (0 : ℝ) ≤ (X : ℝ) / t := by positivity
        linarith
      have hb := hB0 j X
      split_ifs with h
      · nlinarith
      · nlinarith
    calc ps - 3 / 2 + 3 / 2 * r j = ∑ X ∈ Finset.range (2 * t + 1), ((ps - 3 / 2) * B j X +
          3 / 2 * (if ps ≤ (X : ℝ) / t - 1 / 2 then B j X else 0)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hB1 j, hr]; ring
      _ ≤ ∑ X ∈ Finset.range (2 * t + 1), B j X * ((X : ℝ) / t - 1 / 2) := Finset.sum_le_sum hpt
  refine ⟨le_trans hPR hR1, ?_⟩
  rw [hexp]
  have hsum : ∑ j, ‖α j‖ ^ 2 * (ps - 3 / 2 + 3 / 2 * r j) = ps - 3 / 2 + 3 / 2 * R := by
    rw [hR, Finset.mul_sum]
    have : ∑ j, ‖α j‖ ^ 2 * (ps - 3 / 2 + 3 / 2 * r j) =
        (ps - 3 / 2) * ∑ j, ‖α j‖ ^ 2 + ∑ j, 3 / 2 * (‖α j‖ ^ 2 * r j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_; ring
    rw [this, hw]; ring
  calc ps - 3 / 2 * (1 - veProb V ε δ (proj φ) (fun p => ps ≤ p)) ≤ ps - 3 / 2 + 3 / 2 * R := by
        linarith [hPR]
    _ = ∑ j, ‖α j‖ ^ 2 * (ps - 3 / 2 + 3 / 2 * r j) := hsum.symm
    _ ≤ ∑ j, ‖α j‖ ^ 2 * e j :=
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hmark j) (by positivity))

end L16Aux

namespace L16Aux

lemma ptrace2_add {α β : Type} [Fintype β] (A B : Matrix (α × β) (α × β) ℂ) :
    ptrace2 (A + B) = ptrace2 A + ptrace2 B := by
  ext a a'; simp [ptrace2, Finset.sum_add_distrib]

lemma ptrace2_smul {α β : Type} [Fintype β] (c : ℂ) (A : Matrix (α × β) (α × β) ℂ) :
    ptrace2 (c • A) = c • ptrace2 A := by
  ext a a'; simp [ptrace2, Finset.mul_sum]

lemma restrictWin0_add (m b k : ℕ) (A B : Matrix (QCatCVQC.Bits m) (QCatCVQC.Bits m) ℂ) :
    restrictWin0 m b k (A + B) = restrictWin0 m b k A + restrictWin0 m b k B := by
  ext w w'
  simp only [restrictWin0, Matrix.of_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  split_ifs <;> simp

lemma restrictWin0_smul (m b k : ℕ) (c : ℂ) (A : Matrix (QCatCVQC.Bits m) (QCatCVQC.Bits m) ℂ) :
    restrictWin0 m b k (c • A) = c • restrictWin0 m b k A := by
  ext w w'
  simp only [restrictWin0, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  split_ifs <;> simp

lemma veOut_add (V : BinAlg) (t : ℕ) (L : QCatCVQC.Bits (2 * t)) (e : ℕ × Bool × QCatCVQC.Bits t)
    (M N : Matrix (QCatCVQC.Bits V.h) (QCatCVQC.Bits V.h) ℂ) :
    veOut V t (M + N) L e = veOut V t M L e + veOut V t N L e := by
  simp only [veOut, Matrix.mul_add, Matrix.add_mul, Matrix.add_kronecker, ptrace2_add,
    restrictWin0_add]

lemma veOut_smul (V : BinAlg) (t : ℕ) (L : QCatCVQC.Bits (2 * t)) (e : ℕ × Bool × QCatCVQC.Bits t)
    (c : ℂ) (M : Matrix (QCatCVQC.Bits V.h) (QCatCVQC.Bits V.h) ℂ) :
    veOut V t (c • M) L e = c • veOut V t M L e := by
  simp only [veOut, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_kronecker, ptrace2_smul,
    restrictWin0_smul]

lemma veOut_sum (V : BinAlg) (t : ℕ) (L : QCatCVQC.Bits (2 * t)) (e : ℕ × Bool × QCatCVQC.Bits t)
    {ι : Type} (s : Finset ι) (c : ι → ℂ) (M : ι → Matrix (QCatCVQC.Bits V.h) (QCatCVQC.Bits V.h) ℂ) :
    veOut V t (∑ i ∈ s, c i • M i) L e = ∑ i ∈ s, c i • veOut V t (M i) L e := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := veOut_smul V t L e 0 0
    simp only [zero_smul] at this
    simpa using this
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, veOut_add, veOut_smul, ih]

open Classical in
lemma veProb_mix (V : BinAlg) (ε δ : ℝ) {ι : Type} [Fintype ι] (c : ι → ℝ)
    (M : ι → Matrix (QCatCVQC.Bits V.h) (QCatCVQC.Bits V.h) ℂ) (E : ℝ → Prop) :
    veProb V ε δ (∑ i, ((c i : ℝ) : ℂ) • M i) E = ∑ i, c i * veProb V ε δ (M i) E := by
  unfold veProb
  simp only [veOut_sum, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Complex.re_sum,
    Complex.re_ofReal_mul]
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun L _ => ?_
  split_ifs
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  · simp

lemma spectral_proj {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (hA : A.IsHermitian) :
    A = ∑ k, ((hA.eigenvalues k : ℝ) : ℂ) • proj (⇑(hA.eigenvectorBasis k) : n → ℂ) := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext; intro v
  simp only [Matrix.toLin'_apply]
  conv_lhs => rw [eig_decomp A hA v]
  rw [Matrix.mulVec_sum, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis, Matrix.smul_mulVec, proj_mulVec]
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, ip, Complex.real_smul]
  ring

end L16Aux

namespace L16Aux

lemma proj_mul_proj_orth {n K : Type} [Fintype n] [DecidableEq K] (φ : K → n → ℂ)
    (horth : OrthonormalFam φ) (k l : K) (hkl : k ≠ l) : proj (φ k) * proj (φ l) = 0 := by
  have h0 : star (φ k) ⬝ᵥ φ l = 0 := by have := horth k l; simpa [hkl] using this
  ext i j
  simp only [proj, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
  have : ∑ x, φ k i * star (φ k) x * (φ l x * star (φ l) j) =
      φ k i * star (φ l) j * (star (φ k) ⬝ᵥ φ l) := by
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_; ring
  rw [this, h0, mul_zero]

lemma trace_proj_unit {n : Type} [Fintype n] (v : n → ℂ) (hv : IsUnitVec v) :
    (proj v).trace = 1 := by
  have : (proj v).trace = star v ⬝ᵥ v := by
    simp only [proj, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_; ring
  rw [this]; exact hv

lemma psd_sum_proj {n K : Type} [Fintype n] [DecidableEq n] (s : Finset K) (c : K → ℝ)
    (hc : ∀ k ∈ s, 0 ≤ c k) (φ : K → n → ℂ) :
    (∑ k ∈ s, ((c k : ℝ) : ℂ) • proj (φ k)).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine Matrix.PosSemidef.add ?_ (ih (fun k hk => hc k (Finset.mem_insert_of_mem hk)))
    exact (Matrix.posSemidef_vecMulVec_self_star (φ a)).smul
      (Complex.zero_le_real.mpr (hc a (Finset.mem_insert_self a s)))

end L16Aux

open L16Aux in
/-- **Lemma 16** (arXiv:2602.09282v2, pp. 81–82, PDF 84–85). Let `ρ` be a state with
`Pr[p ≥ p* : (p, ρ') ← ValEst^V(ρ, ε, δ)] ≥ 1 − γ` for some `p* ∈ [0, 1]`. Then
`ρ = q_good ρ_good + q_bad ρ_bad`, a mixture over two orthogonal mixed states with `q_bad ≤ √γ`, and
`ρ_good` admits a convex decomposition into pure states `|ψ⟩` with
`Pr[Accept ← V(|ψ⟩)] ≥ p* − (3/2)√γ`. -/
theorem solution (V : BinAlg) (hV : V.Valid) (ε δ : ℝ) (hε : 0 < ε ∧ ε ≤ 1) (hδ : 0 < δ ∧ δ ≤ 1)
    (ρ : Matrix (QCatCVQC.Bits V.h) (QCatCVQC.Bits V.h) ℂ) (hρ : IsDensity ρ) (ps γ : ℝ)
    (hps : 0 ≤ ps ∧ ps ≤ 1) (hγ : 0 ≤ γ) (hest : 1 - γ ≤ veProb V ε δ ρ (fun p => ps ≤ p)) :
    GoodBadDecomp ρ V.op (Real.sqrt γ) (ps - 3 / 2 * Real.sqrt γ) := by
  classical
  have hρH : ρ.IsHermitian := hρ.1.isHermitian
  set φ : QCatCVQC.Bits V.h → QCatCVQC.Bits V.h → ℂ :=
    fun k => (⇑(hρH.eigenvectorBasis k) : QCatCVQC.Bits V.h → ℂ) with hφ
  set lam : QCatCVQC.Bits V.h → ℝ := hρH.eigenvalues with hlam
  have hlam0 : ∀ k, 0 ≤ lam k := fun k => hρ.1.eigenvalues_nonneg k
  have hspec : ρ = ∑ k, ((lam k : ℝ) : ℂ) • proj (φ k) := spectral_proj ρ hρH
  have horth : OrthonormalFam φ := eig_orth ρ hρH
  have hunit : ∀ k, IsUnitVec (φ k) := fun k => by
    have := horth k k; simpa [IsUnitVec] using this
  have hsum1 : ∑ k, lam k = 1 := by
    have h := hρH.trace_eq_sum_eigenvalues
    rw [hρ.2] at h
    have : ((∑ k, lam k : ℝ) : ℂ) = 1 := by push_cast; exact h.symm
    exact_mod_cast this
  set Pr : QCatCVQC.Bits V.h → ℝ := fun k => veProb V ε δ (proj (φ k)) (fun p => ps ≤ p) with hPr
  have hpure : ∀ k, Pr k ≤ 1 ∧ ps - 3 / 2 * (1 - Pr k) ≤ expect V.op (φ k) := fun k =>
    pure_facts V hV ε δ hε hδ (φ k) (hunit k) ps hps.2
  have hmix : veProb V ε δ ρ (fun p => ps ≤ p) = ∑ k, lam k * Pr k := by
    rw [hspec]; exact veProb_mix V ε δ lam (fun k => proj (φ k)) _
  set Gd := Finset.univ.filter (fun k => 1 - Real.sqrt γ ≤ Pr k) with hGd
  set Bd := Finset.univ.filter (fun k => ¬ (1 - Real.sqrt γ ≤ Pr k)) with hBd
  set qg := ∑ k ∈ Gd, lam k with hqg
  set qb := ∑ k ∈ Bd, lam k with hqb
  have hqgb : qg + qb = 1 := by rw [hqg, hqb, Finset.sum_filter_add_sum_filter_not, hsum1]
  have hqg0 : 0 ≤ qg := Finset.sum_nonneg (fun k _ => hlam0 k)
  have hqb0 : 0 ≤ qb := Finset.sum_nonneg (fun k _ => hlam0 k)
  set Mg : Matrix (QCatCVQC.Bits V.h) (QCatCVQC.Bits V.h) ℂ :=
    ∑ k ∈ Gd, ((lam k : ℝ) : ℂ) • proj (φ k) with hMg
  set Mb : Matrix (QCatCVQC.Bits V.h) (QCatCVQC.Bits V.h) ℂ :=
    ∑ k ∈ Bd, ((lam k : ℝ) : ℂ) • proj (φ k) with hMb
  have hρMM : ρ = Mg + Mb := by rw [hspec, hMg, hMb, Finset.sum_filter_add_sum_filter_not]
  -- scaling identities
  have hscale : ∀ (T : Finset (QCatCVQC.Bits V.h)) (q : ℝ), q = ∑ k ∈ T, lam k →
      (q : ℂ) • (((q⁻¹ : ℝ)) : ℂ) • (∑ k ∈ T, ((lam k : ℝ) : ℂ) • proj (φ k)) =
        ∑ k ∈ T, ((lam k : ℝ) : ℂ) • proj (φ k) := by
    intro T q hq
    by_cases h0 : q = 0
    · have hz : ∀ k ∈ T, lam k = 0 := by
        rw [hq] at h0
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hlam0 k)).mp h0
      have : ∑ k ∈ T, ((lam k : ℝ) : ℂ) • proj (φ k) = 0 :=
        Finset.sum_eq_zero (fun k hk => by rw [hz k hk]; simp)
      rw [this, smul_zero, smul_zero]
    · rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h0, Complex.ofReal_one, one_smul]
  have hMg' := hscale Gd qg hqg
  have hMb' := hscale Bd qb hqb
  -- the bad weight
  have hbound : ∑ k, lam k * Pr k ≤ qg + qb * (1 - Real.sqrt γ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => 1 - Real.sqrt γ ≤ Pr k)]
    have h1 : ∑ k ∈ Gd, lam k * Pr k ≤ qg := by
      rw [hqg]; apply Finset.sum_le_sum; intro k _
      have := (hpure k).1
      nlinarith [hlam0 k]
    have h2 : ∑ k ∈ Bd, lam k * Pr k ≤ qb * (1 - Real.sqrt γ) := by
      rw [hqb, Finset.sum_mul]; apply Finset.sum_le_sum; intro k hk
      rw [hBd, Finset.mem_filter] at hk
      have := hk.2
      push Not at this
      nlinarith [hlam0 k]
    linarith
  have hqble : qb ≤ Real.sqrt γ := by
    have hsq := Real.sq_sqrt hγ
    have hkey : Real.sqrt γ * qb ≤ γ := by nlinarith [hest, hmix, hbound, hqgb]
    rcases (Real.sqrt_nonneg γ).eq_or_lt with h0 | hpos
    · -- γ = 0
      have hγ0 : γ = 0 := by nlinarith
      have hall : ∑ k, lam k * (1 - Pr k) ≤ 0 := by
        have : ∑ k, lam k * (1 - Pr k) = ∑ k, lam k - ∑ k, lam k * Pr k := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ => ?_; ring
        rw [this, hsum1]; linarith [hest, hmix]
      have hnn : ∀ k ∈ (Finset.univ : Finset (QCatCVQC.Bits V.h)), 0 ≤ lam k * (1 - Pr k) :=
        fun k _ => mul_nonneg (hlam0 k) (by linarith [(hpure k).1])
      have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (le_antisymm hall
        (Finset.sum_nonneg hnn))
      have hqb0' : qb = 0 := by
        rw [hqb]
        apply Finset.sum_eq_zero
        intro k hk
        rw [hBd, Finset.mem_filter] at hk
        have hlt := hk.2
        push Not at hlt
        have := hz k (Finset.mem_univ k)
        rw [← h0] at hlt
        rcases mul_eq_zero.mp this with h | h
        · exact h
        · exfalso; linarith
      rw [hqb0']; exact Real.sqrt_nonneg γ
    · nlinarith
  refine ⟨qg, qb, ((qg⁻¹ : ℝ) : ℂ) • Mg, ((qb⁻¹ : ℝ) : ℂ) • Mb, hqg0, hqb0, hqgb, ?_, ?_, ?_,
    hqble, ?_⟩
  · rw [hMg', hMb']; exact hρMM
  · rw [hMg', hMb', Finset.sum_mul_sum]
    apply Finset.sum_eq_zero; intro k hk
    apply Finset.sum_eq_zero; intro l hl
    have hkl : k ≠ l := by
      intro h; subst h
      rw [hGd, Finset.mem_filter] at hk
      rw [hBd, Finset.mem_filter] at hl
      exact hl.2 hk.2
    rw [smul_mul_smul_comm, proj_mul_proj_orth φ horth k l hkl, smul_zero]
  · intro hqbpos
    constructor
    · rw [hMb, Finset.smul_sum]
      simp only [smul_smul, ← Complex.ofReal_mul]
      exact psd_sum_proj Bd (fun k => qb⁻¹ * lam k)
        (fun k _ => mul_nonneg (inv_nonneg.mpr hqb0) (hlam0 k)) φ
    · rw [hMb, Matrix.trace_smul, Matrix.trace_sum]
      simp only [Matrix.trace_smul, trace_proj_unit _ (hunit _), smul_eq_mul, mul_one]
      rw [← Complex.ofReal_sum, ← hqb, ← Complex.ofReal_mul, inv_mul_cancel₀ hqbpos.ne',
        Complex.ofReal_one]
  · intro hqgpos
    let e := Gd.equivFin.symm
    refine ⟨Gd.card, fun i => lam (e i) / qg, fun i => φ (e i), ?_, ?_, ?_, ?_, ?_⟩
    · intro i; exact div_nonneg (hlam0 _) hqg0
    · rw [← Finset.sum_div]
      have : ∑ i : Fin Gd.card, lam (e i) = qg := by
        rw [hqg, ← Finset.sum_coe_sort Gd]
        exact Fintype.sum_equiv e _ _ (fun i => rfl)
      rw [this, div_self hqgpos.ne']
    · intro i; exact hunit _
    · rw [hMg, Finset.smul_sum]
      simp only [smul_smul, ← Complex.ofReal_mul]
      rw [← Finset.sum_coe_sort Gd]
      symm
      refine Fintype.sum_equiv e _ _ (fun i => ?_)
      rw [div_eq_inv_mul]
    · intro i
      have hk : 1 - Real.sqrt γ ≤ Pr (e i) := (Finset.mem_filter.mp (e i).2).2
      have := (hpure (e i)).2
      nlinarith [hk]
