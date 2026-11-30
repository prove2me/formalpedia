-- Prove2me | solution 1 for FourBlockIP.Thm2.nfold_value_midpoint_convex
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:10:15.688054+00:00
-- url     : https://prove2.me/submissions/04241ff2-0447-47a7-b288-e585b67c1ef7

import Theorems.hex_ed.hex_67.Thm_FourBlockIP_FPT_lemma_4
import Theorems.hex_8f.hex_f7.Thm_FourBlockIP_FPT_lemma_5
namespace FourBlockIP.Thm2Aux
open FourBlockIP.FPT
theorem valueFn_eq_zero_offset {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (f : SepConvexExt n) (r : Fin m → ℤ) (M : ℕ) (z : Fin m → ℤ) :
    valueFn A f r M z = valueFn A f (r + M • z) 0 0 := by
  simp [valueFn]
theorem midpoint_convex_of_idp (cls : MatrixClass) (M : ℕ)
    (hcls : ClosedUnderInvertingColumns cls) (hidp : IDPAfterDilation cls M)
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (hA : (⟨m, n, A⟩ : SizedMatrix) ∈ cls)
    (r : Fin m → ℤ) (f : SepConvexExt n) (hfin : EverywhereFinite A f) :
    IntMidpointConvex (fun z => (valueFn A f r M z).toReal) := by
  intro z p
  have hfv : ∀ w : Fin m → ℤ, ∃ v : ℝ, valueFn A f r M w = (v : EReal) := by
    intro w
    obtain ⟨v, hv⟩ := hfin (r + M • w)
    exact ⟨v, by rw [valueFn_eq_zero_offset, hv]⟩
  by_cases hp : p = 0
  · subst hp; simp
  obtain ⟨v0, h0⟩ := hfv z
  obtain ⟨v1, h1⟩ := hfv (z - p)
  obtain ⟨v2, h2⟩ := hfv (z + p)
  simp only [h0, h1, h2, EReal.toReal_coe]
  have hpv : castVec p ≠ 0 := by
    intro h; apply hp; funext j
    have := congrFun h j
    simpa [castVec] using this
  let L : AffineSubspace ℝ (Fin m → ℝ) :=
    AffineSubspace.mk' (castVec z) (Submodule.span ℝ {castVec p})
  have hL : Module.finrank ℝ L.direction = 1 := by
    have hd : L.direction = Submodule.span ℝ {castVec p} := AffineSubspace.direction_mk' _ _
    rw [hd]
    exact finrank_span_singleton hpv
  obtain ⟨F, hF, hFeq⟩ := ((lemma_4 cls M hcls).1 hidp) m n A hA f r L hL
  have memL : ∀ c : ℤ, z + c • p ∈ {w : Fin m → ℤ | castVec w ∈ L} := by
    intro c
    simp only [Set.mem_setOf_eq, L, AffineSubspace.mem_mk']
    have : castVec (z + c • p) -ᵥ castVec z = (c : ℝ) • castVec p := by
      funext j; simp [castVec]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have e1 : z - p = z + (-1 : ℤ) • p := by simp [sub_eq_add_neg]
  have e2 : z + p = z + (1 : ℤ) • p := by simp
  have e0 : z = z + (0 : ℤ) • p := by simp
  have F1 : F (castVec (z - p)) = (v1 : EReal) := by
    rw [hFeq _ (e1 ▸ memL (-1)), h1]
  have F2 : F (castVec (z + p)) = (v2 : EReal) := by
    rw [hFeq _ (e2 ▸ memL 1), h2]
  have F0 : F (castVec z) = (v0 : EReal) := by
    rw [hFeq _ (e0 ▸ memL 0), h0]
  have m1 : (castVec (z - p), v1) ∈ {q : (Fin m → ℝ) × ℝ | F q.1 ≤ (q.2 : EReal)} := by
    simp [F1]
  have m2 : (castVec (z + p), v2) ∈ {q : (Fin m → ℝ) × ℝ | F q.1 ≤ (q.2 : EReal)} := by
    simp [F2]
  have hmid := hF m1 m2 (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hpt : (1/2 : ℝ) • (castVec (z - p), v1) + (1/2 : ℝ) • (castVec (z + p), v2) =
      (castVec z, (v1 + v2) / 2) := by
    ext j
    · simp [castVec]; ring
    · simp; ring
  rw [hpt] at hmid
  simp only [Set.mem_setOf_eq, F0] at hmid
  exact_mod_cast hmid
end FourBlockIP.Thm2Aux
namespace FourBlockIP.Thm2Aux
open FourBlockIP.FPT
theorem nfold_closed (r s delta : ℕ) : ClosedUnderInvertingColumns (nfold r s delta) := by
  classical
  intro m n A hA j0
  obtain ⟨k, width, B, D, hB, hD, er, ec, her1, her2, hec, hval⟩ := hA
  let c0 := ec.symm j0
  refine ⟨k, width,
    fun i q c => if (⟨i, c⟩ : Σ i, Fin (width i)) = c0 then -B i q c else B i q c,
    fun i q c => if (⟨i, c⟩ : Σ i, Fin (width i)) = c0 then -D i q c else D i q c,
    ?_, ?_, er, ec, her1, her2, hec, ?_⟩
  · intro i q c; dsimp only; split_ifs <;> simp [abs_neg, hB i q c]
  · intro i q c; dsimp only; split_ifs <;> simp [abs_neg, hD i q c]
  · intro row col
    have hiff : ec col = j0 ↔ col = c0 := by
      constructor
      · intro h; simp [c0, ← h]
      · intro h; simp [h, c0]
    have hv := hval row col
    simp only [invertColumn]
    obtain ⟨c1, c2⟩ := col
    rcases row with q | ⟨i, q⟩
    · simp only at hv ⊢
      by_cases h : (⟨c1, c2⟩ : Σ i, Fin (width i)) = c0
      · rw [if_pos (hiff.2 h), if_pos h, hv]
      · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h, hv]
    · simp only at hv ⊢
      by_cases hc : c1 = i
      · subst hc
        simp only [dif_pos] at hv ⊢
        by_cases h : (⟨c1, c2⟩ : Σ i, Fin (width i)) = c0
        · rw [if_pos (hiff.2 h), if_pos h, hv]
        · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h, hv]
      · rw [dif_neg hc] at hv ⊢
        split_ifs <;> simp [hv]
end FourBlockIP.Thm2Aux
namespace FourBlockIP.Thm2Aux
open FourBlockIP.FPT
open scoped Pointwise
theorem smul_preimage_perm {N : ℕ} (τ : Equiv.Perm (Fin N)) (Q : Set (Fin N → ℝ)) (c : ℝ) :
    c • {y : Fin N → ℝ | (fun j => y (τ j)) ∈ Q} = {y | (fun j => y (τ j)) ∈ c • Q} := by
  ext y
  simp only [Set.mem_smul_set, Set.mem_setOf_eq]
  constructor
  · rintro ⟨y', hy', rfl⟩
    exact ⟨_, hy', rfl⟩
  · rintro ⟨q, hq, hqe⟩
    refine ⟨fun i => q (τ.symm i), by simpa using hq, ?_⟩
    funext i
    have := congrFun hqe (τ.symm i)
    simp only [Pi.smul_apply, Equiv.apply_symm_apply] at this ⊢
    exact this
theorem hasIDP_perm {N : ℕ} (τ : Equiv.Perm (Fin N)) (Q : Set (Fin N → ℝ)) (h : HasIDP Q) :
    HasIDP {y : Fin N → ℝ | (fun j => y (τ j)) ∈ Q} := by
  intro k x hx
  rw [smul_preimage_perm] at hx
  obtain ⟨xs, hxs, hsum⟩ := h k (fun j => x (τ j)) hx
  refine ⟨fun l i => xs l (τ.symm i), fun l => ?_, ?_⟩
  · show (fun j => castVec (fun i => xs l (τ.symm i)) (τ j)) ∈ Q
    convert hxs l using 1
    funext j; simp [castVec]
  · funext i
    have := congrFun hsum (τ.symm i)
    simp only [Equiv.apply_symm_apply, Finset.sum_apply] at this
    simp only [Finset.sum_apply]
    exact this
def permClass (r s delta : ℕ) : MatrixClass :=
  {a | ∃ σ : Equiv.Perm (Fin a.2.1), (⟨a.1, a.2.1, a.2.2.submatrix id σ⟩ : SizedMatrix) ∈ nfold r s delta}
theorem permClass_closed (r s delta : ℕ) : ClosedUnderInvertingColumns (permClass r s delta) := by
  intro m n A hA j
  obtain ⟨σ, hσ⟩ := hA
  refine ⟨σ, ?_⟩
  have := nfold_closed r s delta m n _ hσ (σ.symm j)
  convert this using 3
  funext a b
  simp only [Matrix.submatrix_apply, id, invertColumn]
  congr 1
  simp [Equiv.eq_symm_apply]
theorem permClass_idp (r s delta M : ℕ) (h : IDPAfterDilation (nfold r s delta) M) :
    IDPAfterDilation (permClass r s delta) M := by
  intro m n A hA b
  obtain ⟨σ, hσ⟩ := hA
  have h1 := hasIDP_perm σ _ (h m n _ hσ b)
  convert h1 using 1
  rw [← smul_preimage_perm]
  congr 1
  ext x
  simp only [Set.mem_setOf_eq, Matrix.submatrix_apply, id]
  constructor
  · rintro ⟨hx0, hx⟩
    refine ⟨fun j => hx0 _, ?_⟩
    rw [← hx]; funext i
    exact Equiv.sum_comp σ (fun j => (A i j : ℝ) * x j)
  · rintro ⟨hx0, hx⟩
    refine ⟨fun j => by simpa using hx0 (σ.symm j), ?_⟩
    rw [← hx]; funext i
    exact (Equiv.sum_comp σ (fun j => (A i j : ℝ) * x j)).symm
theorem nfold_value_midpoint_convex : ∃ c : ℕ, ∀ r s delta : ℕ, ∃ M : ℕ, 0 < M ∧
    M ≤ 2 ^ ((c * (max r 1 + s) * delta) ^ (max r 1 * (max r 1 + s))) ∧
    ∀ {m N : ℕ} (X : Matrix (Fin m) (Fin N) ℤ) (σ : Equiv.Perm (Fin N)),
      (⟨m, N, X.submatrix id σ⟩ : SizedMatrix) ∈ nfold r s delta →
      ∀ (r0 : Fin m → ℤ) (f : SepConvexExt N), EverywhereFinite X f →
        IntMidpointConvex (fun z => (valueFn X f r0 M z).toReal) := by
  obtain ⟨c, hc⟩ := lemma_5
  refine ⟨c, fun r s delta => ?_⟩
  obtain ⟨M, hM0, hMb, hidp⟩ := hc r s delta
  refine ⟨M, hM0, hMb, fun {m N} X σ hX r0 f hf => ?_⟩
  exact midpoint_convex_of_idp (permClass r s delta) M (permClass_closed r s delta)
    (permClass_idp r s delta M hidp) X ⟨σ, hX⟩ r0 f hf
end FourBlockIP.Thm2Aux
open FourBlockIP.FPT in
theorem solution : ∃ c : ℕ, ∀ r s delta : ℕ, ∃ M : ℕ, 0 < M ∧
    M ≤ 2 ^ ((c * (max r 1 + s) * delta) ^ (max r 1 * (max r 1 + s))) ∧
    ∀ {m N : ℕ} (X : Matrix (Fin m) (Fin N) ℤ) (σ : Equiv.Perm (Fin N)),
      (⟨m, N, X.submatrix id σ⟩ : SizedMatrix) ∈ nfold r s delta →
      ∀ (r0 : Fin m → ℤ) (f : SepConvexExt N), EverywhereFinite X f →
        IntMidpointConvex (fun z => (valueFn X f r0 M z).toReal) :=
  FourBlockIP.Thm2Aux.nfold_value_midpoint_convex
