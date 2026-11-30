-- Prove2me | solution 1 for NewmanPenrose.metric_reconstruction
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T13:42:30.472251+00:00
-- url     : https://prove2.me/submissions/73a0d756-7840-4b5f-a2f9-a41db8b366bc

import Mathlib
import Definitions.hex_cd.hex_10.Def_NewmanPenrose
open NewmanPenrose

lemma pairings (T : NullTetrad) :
    minkC T.l (mbar T) = 0 ∧ minkC T.n (mbar T) = 0 ∧ minkC (mbar T) (mbar T) = 0 ∧
    minkC (mbar T) T.m = 1 ∧ minkC T.n T.l = -1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [minkC_conj_right T.hreal_l, T.hlm, star_zero]
  · rw [minkC_conj_right T.hreal_n, T.hnm, star_zero]
  · rw [← minkC_conj_both, T.hmm, star_zero]
  · rw [minkC_symm, T.hmmbar]
  · rw [minkC_symm, T.hln]

/-- the linear functional `v ↦ minkC w v`. -/
def pairL (w : Sp) : Sp →ₗ[ℂ] ℂ where
  toFun v := minkC w v
  map_add' v v' := minkC_add_right w v v'
  map_smul' a v := minkC_smul_right a w v

lemma tetrad_li (T : NullTetrad) : LinearIndependent ℂ ![T.l, T.n, T.m, mbar T] := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := pairings T
  rw [Fintype.linearIndependent_iff]
  intro c hc
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hc
  have key : ∀ w : Sp, c 0 * minkC T.l w + c 1 * minkC T.n w + c 2 * minkC T.m w +
      c 3 * minkC (mbar T) w = 0 := by
    intro w
    have := congrArg (fun v => minkC v w) hc
    simp only [minkC_add_left, minkC_smul_left] at this
    simpa [minkC] using this
  have k1 := key T.n; have k2 := key T.l; have k3 := key (mbar T); have k4 := key T.m
  rw [T.hln, T.hnn, minkC_symm T.m T.n, T.hnm, minkC_symm (mbar T) T.n, h2] at k1
  rw [T.hll, h5, minkC_symm T.m T.l, T.hlm, minkC_symm (mbar T) T.l, h1] at k2
  rw [h1, h2, T.hmmbar, h3] at k3
  rw [T.hlm, T.hnm, T.hmm, h4] at k4
  intro i; fin_cases i
  · simpa using k1
  · simpa using k2
  · simpa using k3
  · simpa using k4

theorem solution (T : NewmanPenrose.NullTetrad) (u v : NewmanPenrose.Sp) :
    NewmanPenrose.minkC u v
      = -NewmanPenrose.minkC u T.l * NewmanPenrose.minkC v T.n
        - NewmanPenrose.minkC u T.n * NewmanPenrose.minkC v T.l
        + NewmanPenrose.minkC u T.m * NewmanPenrose.minkC v (NewmanPenrose.mbar T)
        + NewmanPenrose.minkC u (NewmanPenrose.mbar T) * NewmanPenrose.minkC v T.m := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := pairings T
  have hspan : Submodule.span ℂ (Set.range ![T.l, T.n, T.m, mbar T]) = ⊤ :=
    (tetrad_li T).span_eq_top_of_card_eq_finrank' (by simp)
  let F : Sp →ₗ[ℂ] ℂ := pairL u
  let G : Sp →ₗ[ℂ] ℂ := (-minkC u T.l) • pairL T.n - (minkC u T.n) • pairL T.l +
    (minkC u T.m) • pairL (mbar T) + (minkC u (mbar T)) • pairL T.m
  have hFG : F = G := by
    apply LinearMap.ext_on_range hspan
    have e1 : minkC T.m T.l = 0 := by rw [minkC_symm, T.hlm]
    have e2 : minkC (mbar T) T.l = 0 := by rw [minkC_symm, h1]
    have e3 : minkC T.m T.n = 0 := by rw [minkC_symm, T.hnm]
    have e4 : minkC (mbar T) T.n = 0 := by rw [minkC_symm, h2]
    intro i; fin_cases i <;>
      simp [F, G, pairL, T.hll, T.hnn, T.hmm, T.hln, T.hlm, T.hnm, T.hmmbar, h1, h2, h3, h4, h5,
        e1, e2, e3, e4]
  have := LinearMap.congr_fun hFG v
  simp only [F, G, pairL, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul] at this
  rw [this, minkC_symm T.n v, minkC_symm T.l v, minkC_symm (mbar T) v, minkC_symm T.m v]
