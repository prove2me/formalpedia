-- Prove2me | solution 1 for Auto.doublyCancellativeLift_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:10:23.687449+00:00
-- url     : https://prove2.me/submissions/36d170e3-cd4f-4ef2-8571-97aeca04da5c

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_1c.hex_64.Thm_Auto_aux_memW0_finset_sum
public import Theorems.hex_a3.hex_a0.Thm_Auto_aux_memW0_singlyCancellativeLiftSummand

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n J : ℕ) (hn : 1 ≤ n) (_hJ : 1 ≤ J)
    (rho : Fin J → KKernel (n - 1)) (phi : Fin J → ℝ → ℝ)
    (hrho : ∀ j, MemW0 (rho j)) (hphi : ∀ j, MemW0 (phi j)) :
    MemW0 (doublyCancellativeLift n J hn rho phi) := by
  cases n with
  | zero => omega
  | succ k =>
      simp only [Nat.succ_sub_one] at rho hrho ⊢
      unfold doublyCancellativeLift
      simp only [Nat.succ_sub_one]
      apply aux_memW0_finset_sum Finset.univ
      intro j _
      have hSummand :
          (fun u : RealVector (k + 1) × ℝ => ∫ q : ℝ,
            |rho j (fun i => u.1 ⟨i.1, by omega⟩, u.2 - q)| *
              phi j (u.1 ⟨k, by omega⟩ + q) * phi j q) =
            (fun u : RealVector (k + 1) × ℝ => ∫ q : ℝ,
              |rho j (fun i => u.1 i.castSucc, u.2 - q)| *
                phi j (u.1 (Fin.last k) + q) * phi j q) := by
        funext u
        apply integral_congr_ae
        filter_upwards [] with q
        have hvec : (fun i : Fin k => u.1 ⟨i.1, by omega⟩) =
            fun i => u.1 i.castSucc := by
          funext i
          exact congrArg u.1 (Fin.ext rfl)
        have hlast : (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext rfl
        rw [hvec, hlast]
      rw [hSummand]
      exact aux_memW0_singlyCancellativeLiftSummand k (rho j) (hrho j) (phi j) (hphi j)
end Auto
