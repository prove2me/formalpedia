-- Prove2me | solution 1 for NestedLogitAssort.PartialCapture.feas3_iff_feas10
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:00:09.204759+00:00
-- url     : https://prove2.me/submissions/0d1d8f95-4e50-4103-b88b-4641f9192839

import Mathlib
import Definitions.hex_40.hex_e9.Def_NestedLogitAssort_PartialCapture_Feas3
import Definitions.hex_bc.hex_1d.Def_NestedLogitAssort_PartialCapture_Feas10
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
noncomputable section

namespace Round3Identity
open NestedLogitAssort.PartialCapture
/-- `V ↦ V^γ (P/V - x)` is nonincreasing for `0 ≤ γ ≤ 1`, `P, x ≥ 0`. -/
lemma mono {γ x P V1 V2 : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hx : 0 ≤ x) (hP : 0 ≤ P)
    (hV1 : 0 ≤ V1) (h12 : V1 ≤ V2) (hz : V1 = 0 → P = 0) :
    V2 ^ γ * (P / V2 - x) ≤ V1 ^ γ * (P / V1 - x) := by
  have hpow : V1 ^ γ ≤ V2 ^ γ := Real.rpow_le_rpow hV1 h12 hγ0
  have h1 : V2 ^ γ * (P / V2) ≤ V1 ^ γ * (P / V1) := by
    rcases hV1.eq_or_lt with h0 | hpos
    · have hP0 : P = 0 := hz h0.symm
      simp [hP0]
    · have hV2 : 0 < V2 := lt_of_lt_of_le hpos h12
      have e2 : V2 ^ γ * (P / V2) = P * V2 ^ (γ - 1) := by
        rw [Real.rpow_sub_one hV2.ne']; ring
      have e1 : V1 ^ γ * (P / V1) = P * V1 ^ (γ - 1) := by
        rw [Real.rpow_sub_one hpos.ne']; ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hpos h12 (by linarith)) hP
  have h2 : x * V1 ^ γ ≤ x * V2 ^ γ := mul_le_mul_of_nonneg_left hpow hx
  have e : ∀ W : ℝ, W ^ γ * (P / W - x) = W ^ γ * (P / W) - x * W ^ γ := fun W => by ring
  rw [e V2, e V1]
  linarith


variable {M : Type*} {n : ℕ}
noncomputable def Pn (I : Instance M n) (i : M) (S : Finset (Fin n)) : ℝ :=
  ∑ j ∈ S, I.r i j * I.v i j

lemma v_nonneg (I : Instance M n) (i : M) (hw0 : 0 ≤ I.w0 i)
    (hv : ∀ j, 0 ≤ I.v i j) (S : Finset (Fin n)) : 0 ≤ V I i S :=
  add_nonneg hw0 (Finset.sum_nonneg (fun j _ => hv j))

lemma pn_zero (I : Instance M n) (i : M) (hw0 : 0 ≤ I.w0 i)
    (hv : ∀ j, 0 ≤ I.v i j) (S : Finset (Fin n)) (h : V I i S = 0) :
    Pn I i S = 0 := by
  unfold V at h
  have hs0 : 0 ≤ ∑ j ∈ S, I.v i j := Finset.sum_nonneg (fun j _ => hv j)
  have hs : ∑ j ∈ S, I.v i j = 0 := le_antisymm (by linarith) hs0
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hv j)).1 hs
  unfold Pn
  exact Finset.sum_eq_zero (fun j hj => by rw [hz j hj, mul_zero])

lemma k_attained (I : Instance M n) (i : M) (ε : ℝ) (hε : 0 ≤ ε) :
    ∃ S : Finset (Fin n), (∑ j ∈ S, I.v i j ≤ ε) ∧ K I i ε = Pn I i S ∧
      ∀ A : Finset (Fin n), (∑ j ∈ A, I.v i j ≤ ε) → Pn I i A ≤ Pn I i S := by
  classical
  let F : Finset (Finset (Fin n)) := Finset.univ.filter (fun S => ∑ j ∈ S, I.v i j ≤ ε)
  have hF : F.Nonempty := ⟨∅, by simpa [F] using hε⟩
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image F (Pn I i) hF
  have hSw : ∑ j ∈ S, I.v i j ≤ ε := (Finset.mem_filter.mp hS).2
  have hmax' : ∀ A : Finset (Fin n), (∑ j ∈ A, I.v i j ≤ ε) → Pn I i A ≤ Pn I i S := by
    intro A hA
    exact hmax A (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩)
  refine ⟨S, hSw, ?_, hmax'⟩
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨S, hSw, rfl⟩
  · rintro a ⟨A, hA, rfl⟩
    exact hmax' A hA

lemma val_le_T (I : Instance M n) (i : M) (hγ0 : 0 ≤ I.γ i) (hγ1 : I.γ i ≤ 1)
    (hw0 : 0 ≤ I.w0 i) (hv : ∀ j, 0 ≤ I.v i j) (hr : ∀ j, 0 ≤ I.r i j)
    (x : ℝ) (hx : 0 ≤ x) (ε : ℝ) (hε : 0 ≤ ε) :
    ∃ S : Finset (Fin n), val10 I i ε x ≤ T I i S x := by
  obtain ⟨S, hS, hK, _⟩ := k_attained I i ε hε
  refine ⟨S, ?_⟩
  change (I.w0 i + ε) ^ I.γ i * (K I i ε / (I.w0 i + ε) - x) ≤
    V I i S ^ I.γ i * (Pn I i S / V I i S - x)
  rw [hK]
  exact mono hγ0 hγ1 hx (Finset.sum_nonneg (fun j _ => mul_nonneg (hr j) (hv j)))
    (v_nonneg I i hw0 hv S) (by dsimp [V]; linarith) (pn_zero I i hw0 hv S)

lemma T_le_val (I : Instance M n) (i : M) (hw0 : 0 ≤ I.w0 i)
    (hv : ∀ j, 0 ≤ I.v i j) (S : Finset (Fin n)) (x : ℝ) :
    T I i S x ≤ val10 I i (∑ j ∈ S, I.v i j) x := by
  have hε : 0 ≤ ∑ j ∈ S, I.v i j := Finset.sum_nonneg (fun j _ => hv j)
  obtain ⟨A, _, hK, hmax⟩ := k_attained I i _ hε
  have hp : Pn I i S ≤ K I i (∑ j ∈ S, I.v i j) := by
    rw [hK]
    exact hmax S le_rfl
  change V I i S ^ I.γ i * (Pn I i S / V I i S - x) ≤
    V I i S ^ I.γ i * (K I i (∑ j ∈ S, I.v i j) / V I i S - x)
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_right (div_le_div_of_nonneg_right hp (v_nonneg I i hw0 hv S)) x)
    (Real.rpow_nonneg (v_nonneg I i hw0 hv S) _)

lemma identity (I : Instance M n) (i : M) (hγ0 : 0 ≤ I.γ i) (hγ1 : I.γ i ≤ 1)
    (hw0 : 0 ≤ I.w0 i) (hv : ∀ j, 0 ≤ I.v i j) (hr : ∀ j, 0 ≤ I.r i j)
    (x : ℝ) (hx : 0 ≤ x) :
    IsGreatest {w : ℝ | ∃ ε : ℝ, 0 ≤ ε ∧ w = val10 I i ε x}
      (Finset.univ.sup' Finset.univ_nonempty (fun S : Finset (Fin n) => T I i S x)) := by
  classical
  have hb (ε : ℝ) (hε : 0 ≤ ε) : val10 I i ε x ≤
      Finset.univ.sup' Finset.univ_nonempty (fun S : Finset (Fin n) => T I i S x) := by
    obtain ⟨S, hS⟩ := val_le_T I i hγ0 hγ1 hw0 hv hr x hx ε hε
    exact hS.trans (Finset.le_sup' (fun S : Finset (Fin n) => T I i S x) (Finset.mem_univ S))
  constructor
  · obtain ⟨S, _, hS⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun S : Finset (Fin n) => T I i S x)
    have hw : 0 ≤ ∑ j ∈ S, I.v i j := Finset.sum_nonneg (fun j _ => hv j)
    refine ⟨∑ j ∈ S, I.v i j, hw, le_antisymm ?_ (hb _ hw)⟩
    rw [hS]
    exact T_le_val I i hw0 hv S x
  · rintro a ⟨ε, hε, rfl⟩
    exact hb ε hε
end Round3Identity

open NestedLogitAssort.PartialCapture

theorem solution {M : Type*} [Fintype M] {n : ℕ}
    (I : Instance M n)
    (hv0 : 0 ≤ I.v0) (hw0 : ∀ i, 0 ≤ I.w0 i) (hv : ∀ i j, 0 ≤ I.v i j)
    (hr : ∀ i j, 0 ≤ I.r i j) (hanti : ∀ i, Antitone (I.r i))
    (hγ0 : ∀ i, 0 ≤ I.γ i) (hγ1 : ∀ i, I.γ i ≤ 1)
    (x : ℝ) (hx : 0 ≤ x) (y : M → ℝ) :
    Feas3 I x y ↔ Feas10 I x y := by
  constructor
  · rintro ⟨hsum, hT⟩
    refine ⟨hsum, ?_⟩
    intro i ε hε
    obtain ⟨S, hS⟩ := Round3Identity.val_le_T I i (hγ0 i) (hγ1 i) (hw0 i)
      (hv i) (hr i) x hx ε hε
    exact hS.trans (hT i S)
  · rintro ⟨hsum, hval⟩
    refine ⟨hsum, ?_⟩
    intro i S
    exact (Round3Identity.T_le_val I i (hw0 i) (hv i) S x).trans
      (hval i _ (Finset.sum_nonneg (fun j _ => hv i j)))
