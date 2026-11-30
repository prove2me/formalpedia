-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell.kMinor_mul_upper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:48:01.777346+00:00
-- url     : https://prove2.me/submissions/83ebf094-ecb2-49a5-963d-52417aca352c

import Mathlib
import Definitions.hex_0a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProdUpdateDiv
import Definitions.hex_73.hex_e7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DetMulExpand
import Definitions.hex_f0.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUnitOfSumEqOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm
namespace GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell
theorem _root_.solution {F : Type} [CommRing F] {n r : ℕ} (A : Matrix (Fin n) (Fin r) F)
    (C : Matrix (Fin r) (Fin r) F) (hC : ∀ l k, k < l → C l k = 0) (k : ℕ) (hk : k ≤ r) (I : Fin k → Fin n) :
    kMinor (A * C) k hk I = kMinor A k hk I * kMinor C k hk (Fin.castLE hk) := by
  unfold kMinor
  rw [← Matrix.det_mul]
  congr 1
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  symm
  refine Finset.sum_of_injOn (Fin.castLE hk) (Fin.castLE_injective hk).injOn (fun _ _ => Finset.mem_univ _)
    (fun j _ hj => ?_) (fun _ _ => rfl)
  have hjk : (Fin.castLE hk b) < j := by
    rw [Fin.lt_def]
    by_contra hlt
    have hjk' : (j : ℕ) < k := by
      have := b.2
      simp only [Fin.val_castLE] at hlt
      omega
    exact hj ⟨⟨j, hjk'⟩, by simp, by ext; simp⟩
  rw [hC _ _ hjk, mul_zero]
end GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell
