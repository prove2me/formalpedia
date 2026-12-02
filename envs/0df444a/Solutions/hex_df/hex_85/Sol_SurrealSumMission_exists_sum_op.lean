-- Prove2me | solution 1 for SurrealSumMission_exists_sum_op
-- status  : ACCEPTED   (prove)
-- author  : @opfromthestart
-- created : 2026-12-01T20:34:03.427991+00:00
-- url     : https://prove2.me/submissions/2879d029-5654-449e-b989-fea1260f51b3

import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_6f.hex_d6.Def_SurrealSumMission_SurrealLike
import Definitions.hex_93.hex_dd.Def_SurrealSumMission_Cut
import Definitions.hex_ec.hex_92.Def_SurrealSumMission_SumOp

open scoped BigOperators

variable (F : Type*) [SurrealSumMission_SurrealLike F]

noncomputable section
open scoped Classical

def SurrealSumMission_delta (k : ℕ) : ℕ → F := fun n => if n = k then 1 else 0

lemma linearCombination_delta_apply (l : ℕ →₀ F) (n : ℕ) :
    (Finsupp.linearCombination F (SurrealSumMission_delta F) l) n = l n := by
  classical
  rw [Finsupp.linearCombination_apply]
  simp only [Finsupp.sum, Finset.sum_apply]
  calc
    (∑ c ∈ l.support, (l c • SurrealSumMission_delta F c) n) =
        (l n • SurrealSumMission_delta F n) n := by
      apply Finset.sum_eq_single n
      · intro b hb hbn
        simp [SurrealSumMission_delta, Ne.symm hbn]
      · intro hn
        have hln : l n = 0 := by simpa [Finsupp.mem_support_iff] using hn
        simp [SurrealSumMission_delta, hln]
    _ = l n := by simp [SurrealSumMission_delta]

lemma delta_linearIndependent : LinearIndependent F (SurrealSumMission_delta F) := by
  rw [linearIndependent_iff]
  intro l hl
  ext n
  have h := congrFun hl n
  rw [linearCombination_delta_apply] at h
  exact h



theorem solution : Nonempty (SurrealSumMission_SumOp F) := by
  classical
  let hs := (delta_linearIndependent F).linearIndepOn_id
  let b := Module.Basis.extend hs
  let coeff : hs.extend (Set.subset_univ _) → F :=
    fun i => if (i : ℕ → F) ∈ Set.range (SurrealSumMission_delta F) then 1 else 0
  let L : (ℕ → F) →ₗ[F] F := b.constr F coeff
  refine ⟨SurrealSumMission_SumOp.mk L ?_ ?_ ?_ ?_⟩
  · intro f g
    exact L.map_add f g
  · intro f g h
    have hfg : f = g := funext h
    rw [hfg]
  · intro k
    let i : hs.extend (Set.subset_univ _) :=
      ⟨SurrealSumMission_delta F k,
        hs.subset_extend (Set.subset_univ _) (Set.mem_range_self k)⟩
    have hb : b i = SurrealSumMission_delta F k := Module.Basis.extend_apply_self hs i
    have hcoeff : coeff i = 1 := by
      simp [coeff, i]
    calc
      L (SurrealSumMission_delta F k) = L (b i) := by rw [hb]
      _ = coeff i := b.constr_basis F coeff i
      _ = 1 := hcoeff
  · intro c f
    change L (c • f) = c • L f
    exact L.map_smul c f

