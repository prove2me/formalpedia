-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TorusChar.v_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:19:51.262017+00:00
-- url     : https://prove2.me/submissions/22c6a950-91ad-42f2-9507-de534f617415

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_cb.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryCharacterFacts
import Theorems.hex_b8.hex_c0.Thm_GlobalTheory_CompanionTheory_TorusChar_diag_ne_zero
import Theorems.hex_95.hex_40.Thm_GlobalTheory_CompanionTheory_TorusChar_diag_rel
import Theorems.hex_98.hex_6a.Thm_GlobalTheory_CompanionTheory_TorusChar_v_eq_zpow
import Theorems.hex_4e.hex_79.Thm_GlobalTheory_CompanionTheory_TorusChar_sq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusChar
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
variable {σ : L →+* L} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.TorusChar
theorem _root_.solution {ϖ : L}
    (hϖ : Valued.v ϖ = ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)))
    (hσv : ∀ x, Valued.v (σ x) = Valued.v x) {t : GU σ n} (ht : IsDiagM (t : GL (Fin n) L)) (i : Fin n) :
    Valued.v (((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i i) = (Valued.v ϖ) ^ eps n (ordVec t) i := by
  have hi := i.2
  let j : Fin n := ⟨n - 1 - i.val, by omega⟩
  have hj : j.val = n - 1 - i.val := rfl
  have hij : i.val + j.val + 1 = n := by omega
  have hv : Valued.v (((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i i) *
      Valued.v (((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) j j) = 1 := by
    rw [← hσv (((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i i), ← map_mul, diag_rel ht hij, map_one]
  unfold eps
  by_cases h1 : i.val < n / 2
  · have e1 : ext0 (ordVec t) i.val = ordL (((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i i) := by
      unfold ext0; rw [dif_pos h1]; rfl
    have e2 : ext0 (ordVec t) (n - 1 - i.val) = 0 := by
      unfold ext0; rw [dif_neg (by omega)]
    rw [e1, e2, sub_zero]
    exact v_eq_zpow hϖ (diag_ne_zero ht i)
  · have e1 : ext0 (ordVec t) i.val = 0 := by
      unfold ext0; rw [dif_neg h1]
    by_cases h2 : j.val < n / 2
    · have e2 : ext0 (ordVec t) (n - 1 - i.val) =
          ordL (((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) j j) := by
        unfold ext0; rw [dif_pos (by omega)]; rfl
      rw [e1, e2, zero_sub, zpow_neg, ← v_eq_zpow hϖ (diag_ne_zero ht j)]
      exact eq_inv_of_mul_eq_one_left hv
    · have hji : j = i := Fin.ext (by omega)
      have e2 : ext0 (ordVec t) (n - 1 - i.val) = 0 := by
        unfold ext0; rw [dif_neg (by omega)]
      rw [e1, e2, sub_zero, zpow_zero]
      rw [hji] at hv
      exact sq_one hv
end GlobalTheory.CompanionTheory.TorusChar
