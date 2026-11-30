-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagBun.Adapted.exists_adapted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:36:28.473693+00:00
-- url     : https://prove2.me/submissions/5061fc18-93a0-47bf-89b3-468ead00a812

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_ff.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagBasisChangeIntegral
import Theorems.hex_42.hex_f2.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Adapted_isUnit_det_of_red
import Theorems.hex_86.hex_7a.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Adapted_flagStep_of_le
import Theorems.hex_ad.hex_d6.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Adapted_exists_cols

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Adapted
open IsLocalRing
variable {K : Type} [Field K] (R : Subring K) [IsLocalRing R]
namespace GlobalTheory.CompanionTheory.Ar.FlagBun.Adapted
theorem _root_.solution : ∀ (K : Type) [Field K] (R : Subring K) [IsLocalRing R] (r : ℕ) (g : Fin r → Fin r → K),
    (∀ k : Fin r, ∃ D Ee : Fin ((k : ℕ) + 1) → Fin r → K, (∀ l i, D l i ∈ R) ∧ (∀ l i, Ee l i ∈ R) ∧
      (∀ l l', ∑ i, Ee l i * D l' i = if l = l' then 1 else 0) ∧ ∀ l, D l ∈ flagStep K g ((k : ℕ) + 1)) →
    ∃ P : Matrix (Fin r) (Fin r) K, (∀ a b, P a b ∈ R) ∧ P.det ≠ 0 ∧ P.det⁻¹ ∈ R ∧
      ∀ i, flagStep K (fun k a => P a k) i = flagStep K g i := by
  intro K _ R _ r g H
  obtain ⟨p, hind, hfl⟩ := exists_cols R g H r le_rfl
  have hS : {a : Fin r | (a : ℕ) < r} = Set.univ := by
    ext a
    simp [a.2]
  rw [hS, linearIndepOn_univ] at hind
  obtain ⟨u, hu⟩ := isUnit_det_of_red R p hind
  have hdet : (R.subtype.mapMatrix (Matrix.of fun i a => p a i)).det =
      (((Matrix.of fun i a => p a i).det : R) : K) :=
    (RingHom.map_det R.subtype _).symm
  refine ⟨R.subtype.mapMatrix (Matrix.of fun i a => p a i), ?_, ?_, ?_, ?_⟩
  · intro a b
    exact (p b a).2
  · rw [hdet, ← hu]
    exact_mod_cast u.ne_zero
  · rw [hdet, ← hu]
    have hmul : ((u : R) : K) * (((u⁻¹ : Rˣ) : R) : K) = 1 := by
      rw [← Subring.coe_mul, Units.mul_inv]
      rfl
    rw [inv_eq_of_mul_eq_one_right hmul]
    exact ((u⁻¹ : Rˣ) : R).2
  · intro i
    show flagStep K (fun a j => (p a j : K)) i = flagStep K g i
    by_cases hi : i ≤ r
    · exact hfl i hi
    · push_neg at hi
      rw [flagStep_of_le _ hi.le, flagStep_of_le g hi.le]
      exact hfl r le_rfl
end GlobalTheory.CompanionTheory.Ar.FlagBun.Adapted
