-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_svt_singular_pair
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-07T10:41:05.231198+00:00
-- url     : https://prove2.me/submissions/e3fcb51e-2ba1-4658-a2c1-e032e37d1f10

import Mathlib
import Definitions.hex_5f.hex_de.Def_QSVT19_Main_Setting

open Matrix QSVT19.Main
set_option autoImplicit false
set_option maxHeartbeats 850000

private theorem outer_mulvec {I J : Type*} [Fintype J] (u : I → ℂ) (v w : J → ℂ) :
    vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext j
  change (∑ i : J, u j*v i*w i) = (∑ i : J, v i*w i)*u j
  rw [mul_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem row_outer {I J : Type*} [Fintype I] (w u : I → ℂ) (v : J → ℂ) (a : ℂ) :
    w ᵥ* (a • vecMulVec u v) = (a*(w ⬝ᵥ u)) • v := by
  ext j
  change (∑ i : I, w i * ((a • vecMulVec u v) i j)) = _
  simp only [Matrix.smul_apply,vecMulVec_apply,smul_eq_mul]
  change _ = (a*(∑ i : I, w i*u i))*v j
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem row_svd {I : Type*} [Fintype I] [DecidableEq I]
    {U P Q : Matrix I I ℂ} (S : ProjUnitarySVD U P Q) (j : Fin (min S.d S.dt)) :
    star (S.ψtmin j) ᵥ* (Q*U*P) = (S.ς j:ℂ) • star (S.ψmin j) := by
  classical
  have H (l : Fin (min S.d S.dt)) : star (S.ψtmin j) ⬝ᵥ S.ψtmin l = if l = j then 1 else 0 := by
    unfold ProjUnitarySVD.ψtmin
    rw [S.orthonormal_ψt]
    have he : j.castLE (min_le_right S.d S.dt) = l.castLE (min_le_right S.d S.dt) ↔ l = j := by
      constructor
      · intro h
        exact Fin.ext (congrArg (fun x : Fin S.dt => x.val) h).symm
      · rintro rfl
        rfl
    simp only [he]
  have HS : Q*U*P = ∑ l : Fin (min S.d S.dt), (S.ς l:ℂ) • vecMulVec (S.ψtmin l) (star (S.ψmin l)) :=
    S.svd
  rw [HS,vecMul_sum]
  simp_rw [row_outer,H]
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hl
    simp [hl]
  · simp

private theorem column_svd {I : Type*} [Fintype I] [DecidableEq I]
    {U P Q : Matrix I I ℂ} (S : ProjUnitarySVD U P Q) (j : Fin (min S.d S.dt)) :
    (Q*U*P) *ᵥ S.ψmin j = (S.ς j:ℂ) • S.ψtmin j := by
  classical
  have H (l : Fin (min S.d S.dt)) : star (S.ψmin l) ⬝ᵥ S.ψmin j = if l = j then 1 else 0 := by
    unfold ProjUnitarySVD.ψmin
    rw [S.orthonormal_ψ]
    have he : l.castLE (min_le_left S.d S.dt) = j.castLE (min_le_left S.d S.dt) ↔ l = j := by
      constructor
      · intro h
        exact Fin.ext (congrArg (fun x : Fin S.d => x.val) h)
      · rintro rfl
        rfl
    simp only [he]
  have HS : Q*U*P = ∑ l : Fin (min S.d S.dt), (S.ς l:ℂ) • vecMulVec (S.ψtmin l) (star (S.ψmin l)) :=
    S.svd
  rw [HS,sum_mulVec]
  simp_rw [smul_mulVec,outer_mulvec,H]
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hl
    simp [hl]
  · simp

theorem solution {I : Type*} [Fintype I] [DecidableEq I]
    {U P Q : Matrix I I ℂ} (S : ProjUnitarySVD U P Q) (f : ℝ → ℂ)
    {s : ℝ} (hs : 0 < s) (v u : I → ℂ)
    (huv : (Q*U*P) *ᵥ v = (s:ℂ) • u)
    (hvu : (Q*U*P)ᴴ *ᵥ u = (s:ℂ) • v) :
    svtOdd f S *ᵥ v = f s • u := by
  classical
  let c (j : Fin (min S.d S.dt)) := star (S.ψmin j) ⬝ᵥ v
  let d (j : Fin (min S.d S.dt)) := star (S.ψtmin j) ⬝ᵥ u
  have E₁ (j : Fin (min S.d S.dt)) : (S.ς j:ℂ)*c j = (s:ℂ)*d j := by
    have e := congrArg (fun z => star (S.ψtmin j) ⬝ᵥ z) huv
    rw [dotProduct_mulVec,row_svd S j,dotProduct_smul,smul_dotProduct] at e
    exact e
  have E₂ (j : Fin (min S.d S.dt)) : (S.ς j:ℂ)*d j = (s:ℂ)*c j := by
    have e := congrArg (fun z => star (S.ψmin j) ⬝ᵥ z) hvu
    have H : star (S.ψmin j) ᵥ* (Q*U*P)ᴴ = (S.ς j:ℂ) • star (S.ψtmin j) := by
      have H' := congrArg star (column_svd S j)
      have Hreal : star (S.ς j:ℂ) = (S.ς j:ℂ) := Complex.conj_ofReal _
      simpa only [star_mulVec,star_smul,Hreal] using H'
    rw [dotProduct_mulVec,H,dotProduct_smul,smul_dotProduct] at e
    exact e
  have Hc (j : Fin (min S.d S.dt)) (hn : c j ≠ 0) : S.ς j = s := by
    have H : ((S.ς j:ℂ)^2-(s:ℂ)^2)*c j = 0 := by linear_combination (S.ς j:ℂ)*E₁ j + (s:ℂ)*E₂ j
    have H' : (S.ς j)^2 = s^2 := by
      apply Complex.ofReal_injective
      push_cast
      exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_right hn)
    exact (sq_eq_sq₀ (S.ς_nonneg j) hs.le).mp H'
  have hsc : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have HU : (s:ℂ) • u = ∑ j : Fin (min S.d S.dt), ((S.ς j:ℂ)*c j) • S.ψtmin j := by
    rw [← huv,S.svd,sum_mulVec]
    simp only [smul_mulVec,outer_mulvec,smul_smul,c,ProjUnitarySVD.ψmin,ProjUnitarySVD.ψtmin]
  have HU' : u = ∑ j : Fin (min S.d S.dt), c j • S.ψtmin j := by
    apply (smul_right_injective (I → ℂ) hsc)
    change (s:ℂ) • u = (s:ℂ) • _
    rw [HU,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_smul]
    by_cases hn : c j = 0
    · simp [hn]
    · rw [Hc j hn]
  rw [svtOdd,sum_mulVec,HU',Finset.smul_sum]
  simp only [smul_mulVec,outer_mulvec,smul_smul]
  apply Finset.sum_congr rfl
  intro j _
  change (f (S.ς j)*c j) • S.ψtmin j = (f s*c j) • S.ψtmin j
  by_cases hn : c j = 0
  · simp [hn]
  · rw [Hc j hn]
