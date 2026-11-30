-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunAlg.exists_pow_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:56:52.723128+00:00
-- url     : https://prove2.me/submissions/e85928f8-3705-4fe6-8a21-f6ffc7063ad8

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_e2.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeOfFiniteProjective
import Definitions.hex_ae.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MulMemSqOfSmulEqZero
import Theorems.hex_f3.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamEx_FunAlg_translate_mem
import Theorems.hex_95.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamEx_FunAlg_augIdeal_fg
import Theorems.hex_94.hex_e9.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamEx_FunAlg_det_trick
import Theorems.hex_51.hex_2e.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamEx_FunAlg_mul_mem_sq_of_smul_eq_zero
import Theorems.hex_e3.hex_54.Thm_GlobalTheory_CompanionTheory_Ar_BT_OrderApi_mem_augIdeal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.BT
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunAlg
variable {R : Type} [CommRing R] {T : Type} [CommGroup T]
namespace GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunAlg
theorem _root_.solution [IsDomain R] [Finite T] {A : Subalgebra R (T → R)} (hA : IsHopfOrder A) (n : R)
    (hn : ∀ x : omega A, n • x = 0) : ∃ k : ℕ, ∀ f : T → R, n ^ k • f ∈ A := by
  classical
  haveI := Fintype.ofFinite T
  obtain ⟨u, k, hu, huk⟩ := det_trick (augIdeal A) (augIdeal_fg hA) (algebraMap R A n)
    (mul_mem_sq_of_smul_eq_zero n hn)
  have hu1 : (u : T → R) 1 = n ^ k := by
    have h2 : evalAt A 1 (u - algebraMap R A n ^ k) = 0 := huk
    rw [map_sub, map_pow, AlgHom.commutes] at h2
    exact sub_eq_zero.1 h2
  have hut : ∀ t : T, t ≠ 1 → (u : T → R) t = 0 := by
    intro t ht
    obtain ⟨d, hd, hfull⟩ := hA.full
    have hg : (⟨d • Pi.single t (1 : R), hfull _⟩ : A) ∈ augIdeal A := by
      rw [OrderApi.mem_augIdeal]
      simp [Pi.single_apply, ht.symm]
    have h1 := congrFun (congrArg Subtype.val (hu _ hg)) t
    have h2 : (u : T → R) t * d = 0 := by simpa using h1
    exact (mul_eq_zero.1 h2).resolve_right hd
  have hδ : ∀ t : T, n ^ k • (Pi.single t (1 : R) : T → R) ∈ A := by
    intro t
    have h1 := translate_mem hA u.2 t⁻¹
    convert h1 using 1
    ext x
    by_cases hx : x = t
    · subst hx
      simp [hu1]
    · have : t⁻¹ * x ≠ 1 := fun h => hx (by rw [inv_mul_eq_one] at h; exact h.symm)
      simp [Pi.single_apply, hx, hut _ this]
  refine ⟨k, fun f => ?_⟩
  have h1 : n ^ k • f = ∑ t, f t • (n ^ k • (Pi.single t (1 : R) : T → R)) := by
    ext x
    simp [Finset.sum_apply, Pi.single_apply, mul_comm]
  rw [h1]
  exact sum_mem fun t _ => A.smul_mem (hδ t) _
end GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunAlg
