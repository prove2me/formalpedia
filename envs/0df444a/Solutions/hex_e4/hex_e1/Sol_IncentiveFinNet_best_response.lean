-- Prove2me | solution 1 for IncentiveFinNet.best_response
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T00:44:58.042289+00:00
-- url     : https://prove2.me/submissions/5f310938-0f48-4216-ac27-ee0c4481e849

import Definitions.hex_8b.hex_e0.Def_IncentiveFinNet_NetworkSetting
import Definitions.hex_b0.hex_45.Def_IncentiveFinNet_Q
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Matrix IncentiveFinNet

theorem aux_gram {n : ℕ} (S : NetworkSetting n) (j : Fin n) :
    IsUnit (((2 * S.γ j) • (S.Psi j * S.Sig j * (S.Psi j).transpose)).det) := by
  rw [← Matrix.isUnit_iff_isUnit_det]
  have hinj : Function.Injective (S.Psi j).vecMul := by
    intro x y h
    funext a
    have key : ∀ z : {k // k ∈ S.J j} → ℝ, Matrix.vecMul z (S.Psi j) a.1 = z a := by
      intro z
      simp only [Matrix.vecMul, dotProduct, IncentiveFinNet.NetworkSetting.Psi, Matrix.of_apply]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb
        have : ¬ a.1 = b.1 := fun e => hb (Subtype.ext e).symm
        simp [this]
      · simp
    have h' : Matrix.vecMul x (S.Psi j) a.1 = Matrix.vecMul y (S.Psi j) a.1 := congrFun h a.1
    rwa [key, key] at h'
  have hpd : (S.Psi j * S.Sig j * (S.Psi j).transpose).PosDef := by
    have h := (S.Sig_posDef j).mul_mul_conjTranspose_same hinj
    have e : (S.Psi j).conjTranspose = (S.Psi j).transpose := Matrix.conjTranspose_eq_transpose_of_trivial _
    rwa [e] at h
  have : ((2 * S.γ j) • (S.Psi j * S.Sig j * (S.Psi j).transpose)).PosDef :=
    hpd.smul (by have := S.γ_pos j; positivity)
  exact this.isUnit

theorem aux_psi_mulVec {n : ℕ} (S : NetworkSetting n) (j : Fin n) (x : Fin n → ℝ) (a : {k // k ∈ S.J j}) :
    (S.Psi j).mulVec x a = x a.1 := by
  simp only [Matrix.mulVec, dotProduct, IncentiveFinNet.NetworkSetting.Psi, Matrix.of_apply]
  rw [Finset.sum_eq_single a.1]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem aux_psiT_zero {n : ℕ} (S : NetworkSetting n) (j : Fin n) (y : {k // k ∈ S.J j} → ℝ) (k : Fin n) (hk : k ∉ S.J j) :
    (S.Psi j).transpose.mulVec y k = 0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, IncentiveFinNet.NetworkSetting.Psi, Matrix.of_apply]
  refine Finset.sum_eq_zero (fun a _ => ?_)
  have : ¬ k = a.1 := fun e => hk (e ▸ a.2)
  simp [this]

theorem aux_Qsupp {n : ℕ} (S : NetworkSetting n) (j : Fin n) (v : Fin n → ℝ) (k : Fin n) (hk : k ∉ S.J j) :
    (Q S j).mulVec v k = 0 := by
  unfold IncentiveFinNet.Q
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact aux_psiT_zero S j _ k hk

theorem aux_foc {n : ℕ} (S : NetworkSetting n) (j : Fin n) (v : Fin n → ℝ) (k : Fin n) (hk : k ∈ S.J j) :
    2 * S.γ j * ((S.Sig j).mulVec ((Q S j).mulVec v)) k = v k := by
  set G := (2 * S.γ j) • (S.Psi j * S.Sig j * (S.Psi j).transpose) with hG
  have hu := aux_gram S j
  rw [← hG] at hu
  have e : (S.Psi j).mulVec ((2 * S.γ j) • (S.Sig j).mulVec ((Q S j).mulVec v)) = (S.Psi j).mulVec v := by
    have : (2 * S.γ j) • (S.Psi j * S.Sig j * Q S j) = G * G⁻¹ * S.Psi j := by
      unfold IncentiveFinNet.Q
      rw [← hG, hG]
      simp only [Matrix.smul_mul, Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv _ hu, Matrix.one_mul] at this
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.smul_mulVec, this]
  have := congrFun e ⟨k, hk⟩
  rw [aux_psi_mulVec, aux_psi_mulVec] at this
  simpa using this

theorem aux_complete {n : ℕ} (S : NetworkSetting n) (j : Fin n) (v w : Fin n → ℝ) (hw : ∀ k, k ∉ S.J j → w k = 0) :
    dotProduct w v - S.γ j * dotProduct w ((S.Sig j).mulVec w)
      = (dotProduct ((Q S j).mulVec v) v - S.γ j * dotProduct ((Q S j).mulVec v) ((S.Sig j).mulVec ((Q S j).mulVec v)))
        - S.γ j * dotProduct (w - (Q S j).mulVec v) ((S.Sig j).mulVec (w - (Q S j).mulVec v)) := by
  set s := (Q S j).mulVec v with hs
  set d := w - s with hd
  have hwd : w = s + d := by rw [hd]; abel
  have hdsupp : ∀ k, k ∉ S.J j → d k = 0 := by
    intro k hk
    rw [hd, Pi.sub_apply, hw k hk, hs, aux_Qsupp S j v k hk, sub_zero]
  have sym : (S.Sig j).transpose = S.Sig j := by
    have := (S.Sig_posDef j).isHermitian
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have cross : dotProduct s ((S.Sig j).mulVec d) = dotProduct d ((S.Sig j).mulVec s) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, sym, dotProduct_comm]
  have dv : dotProduct d v = 2 * S.γ j * dotProduct d ((S.Sig j).mulVec s) := by
    unfold dotProduct
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases hk : k ∈ S.J j
    · have := aux_foc S j v k hk
      rw [← hs] at this
      rw [← this]; ring
    · rw [hdsupp k hk]; ring
  rw [hwd]
  simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct]
  rw [cross, dv]; ring

theorem aux_br {n : ℕ} (S : NetworkSetting n) (P : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    (fun k => bestResponse S P k j) = (Q S j).mulVec (fun l => S.M l j - P l j) := by
  funext k
  rfl

theorem aux_main {n : ℕ} (S : NetworkSetting n) (P : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : (∀ k, k ∉ S.J j → bestResponse S P k j = 0) ∧ ∀ W' : Matrix (Fin n) (Fin n) ℝ, (∀ k, k ∉ S.J j → W' k j = 0) → S.utility j W' P ≤ S.utility j (bestResponse S P) P ∧ (S.utility j W' P = S.utility j (bestResponse S P) P → ∀ k, W' k j = bestResponse S P k j) := by
  refine ⟨fun k hk => ?_, fun W' hW' => ?_⟩
  · have : bestResponse S P k j = (Q S j).mulVec (fun l => S.M l j - P l j) k := congrFun (aux_br S P j) k
    rw [this]; exact aux_Qsupp S j _ k hk
  have U : ∀ X : Matrix (Fin n) (Fin n) ℝ, S.utility j X P = dotProduct (fun k => X k j) (fun l => S.M l j - P l j)
      - S.γ j * dotProduct (fun k => X k j) ((S.Sig j).mulVec (fun k => X k j)) := fun X => rfl
  have key := aux_complete S j (fun l => S.M l j - P l j) (fun k => W' k j) hW'
  rw [← aux_br S P j] at key
  rw [U, U]
  set d := (fun k => W' k j) - (fun k => bestResponse S P k j) with hd
  have nonneg : 0 ≤ dotProduct d ((S.Sig j).mulVec d) := by
    have := (S.Sig_posDef j).posSemidef.dotProduct_mulVec_nonneg d
    simpa using this
  have γp := S.γ_pos j
  refine ⟨?_, fun he k => ?_⟩
  · rw [key]
    have := mul_nonneg γp.le nonneg
    linarith
  · rw [key] at he
    have h0 : dotProduct d ((S.Sig j).mulVec d) = 0 := by
      have : S.γ j * dotProduct d ((S.Sig j).mulVec d) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left γp.ne'
    have : d = 0 := by
      by_contra hne
      have := (S.Sig_posDef j).dotProduct_mulVec_pos hne
      simp only [star_trivial] at this
      linarith
    have := congrFun this k
    rw [hd, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
    exact this
end

open Matrix
namespace IncentiveFinNet

/-- **A.1, best-response display**, Jalan, Chakrabarti, Sarkar, arXiv:2212.06808v3, p.33:
for prices `P`, agent `j`'s utility-maximizing contract sizes are
`W_ij = e_iᵀ Ψ_jᵀ (2γ_j Ψ_j Σ_j Ψ_jᵀ)⁻¹ Ψ_j (M − P) e_j = e_iᵀ Q_j (M − P) e_j`.

Stated for every agent `j` and every price matrix `P`: the column `j` of `bestResponse S P`
(1) vanishes outside `J_j`; (2) gives agent `j` at least the utility of any `W′` whose column `j`
vanishes outside `J_j`; (3) is the unique such maximizer.

**Formalization Note** `g_j(W′, P)` depends on `W′` only through its column `j`, so the
maximization over columns is stated through matrices `W′`. The skew-symmetry `P = −Pᵀ` of the
page is not needed and not assumed. -/
theorem _root_.solution {n : ℕ} (S : NetworkSetting n) (P : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : (∀ k, k ∉ S.J j → bestResponse S P k j = 0) ∧ ∀ W' : Matrix (Fin n) (Fin n) ℝ, (∀ k, k ∉ S.J j → W' k j = 0) → S.utility j W' P ≤ S.utility j (bestResponse S P) P ∧ (S.utility j W' P = S.utility j (bestResponse S P) P → ∀ k, W' k j = bestResponse S P k j)  := by
  exact aux_main S P j


end IncentiveFinNet

