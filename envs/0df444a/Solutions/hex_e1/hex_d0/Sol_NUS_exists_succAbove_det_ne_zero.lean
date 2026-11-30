-- Prove2me | solution 1 for NUS.exists_succAbove_det_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:40:30.331157+00:00
-- url     : https://prove2.me/submissions/bfd17658-2d83-48b3-911b-48226198b56d

import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Definitions.hex_d3.hex_9a.Def_NUSLean_FinalDeterminant
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply



set_option autoImplicit false
open NUS
open Finset Matrix
namespace NUS
theorem _root_.solution {F : Type*} [Field F] {m : ℕ}
    (A : Matrix (Fin m) (Fin (m + 1)) F) (hA : LinearIndependent F (fun i => A i)) :
    ∃ c : Fin (m + 1), (A.submatrix id c.succAbove).det ≠ 0 := by
  classical
  -- rank–nullity: the kernel of `x ↦ A *ᵥ x` is one-dimensional
  have hrank : A.rank = m := by
    have h := hA.rank_matrix
    simpa using h
  have hker : Module.finrank F (LinearMap.ker A.mulVecLin) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [Module.finrank_pi] at hrn
    rw [Matrix.rank] at hrank
    simp only [Fintype.card_fin] at hrn
    omega
  let z' := Module.finBasisOfFinrankEq F (LinearMap.ker A.mulVecLin) hker
  have hz0 : ((z' 0 : LinearMap.ker A.mulVecLin) : Fin (m + 1) → F) ≠ 0 := by
    intro h
    exact z'.ne_zero 0 (Subtype.ext h)
  obtain ⟨c, hc⟩ : ∃ c, ((z' 0 : LinearMap.ker A.mulVecLin) : Fin (m + 1) → F) c ≠ 0 := by
    by_contra h
    push Not at h
    exact hz0 (funext h)
  refine ⟨c, fun hdet => ?_⟩
  obtain ⟨v, hv0, hvz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  set w : Fin (m + 1) → F := c.insertNth 0 v with hwdef
  have hw : A *ᵥ w = 0 := by
    funext j
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succAbove (fun k => A j k * w k) c]
    have hzero : w c = 0 := by rw [hwdef]; exact Fin.insertNth_apply_same (α := fun _ => F) c 0 v
    have hrest : ∀ j' : Fin m, w (c.succAbove j') = v j' := by
      intro j'
      rw [hwdef]
      exact Fin.insertNth_apply_succAbove (α := fun _ => F) c 0 v j'
    rw [hzero, mul_zero, zero_add]
    have := congrFun hvz j
    rw [Matrix.mulVec, dotProduct] at this
    simp only [Matrix.submatrix_apply, id_eq] at this
    simp only [hrest]
    exact this
  have hwker : w ∈ LinearMap.ker A.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hw
  -- the kernel is spanned by `z' 0`, and `w` vanishes at `c` while `z' 0` does not
  set q : LinearMap.ker A.mulVecLin := ⟨w, hwker⟩ with hqdef
  have hq : q = z'.repr q 0 • z' 0 := by
    conv_lhs => rw [← z'.sum_repr q]
    rw [Fin.sum_univ_one]
  have hwc : w c = z'.repr q 0 * ((z' 0 : LinearMap.ker A.mulVecLin) : Fin (m + 1) → F) c := by
    have := congrArg (fun x : LinearMap.ker A.mulVecLin => (x : Fin (m + 1) → F) c) hq
    simpa using this
  have hzc : w c = 0 := by rw [hwdef]; exact Fin.insertNth_apply_same (α := fun _ => F) c 0 v
  have hcoeff : z'.repr q 0 = 0 := by
    rw [hzc] at hwc
    rcases mul_eq_zero.mp hwc.symm with h | h
    · exact h
    · exact absurd h hc
  have hqzero : q = 0 := by
    rw [hq, hcoeff, zero_smul]
  have hwzero : w = 0 := congrArg (fun x : LinearMap.ker A.mulVecLin => (x : Fin (m + 1) → F)) hqzero
  apply hv0
  funext j'
  have h1 := congrFun hwzero (c.succAbove j')
  rw [hwdef] at h1
  rw [Fin.insertNth_apply_succAbove] at h1
  simpa using h1
end NUS
