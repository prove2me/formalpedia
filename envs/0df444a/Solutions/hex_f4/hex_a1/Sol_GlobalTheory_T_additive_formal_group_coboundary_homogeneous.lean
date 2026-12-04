-- Prove2me | solution 1 for GlobalTheory.T.additive_formal_group_coboundary_homogeneous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T11:51:02.129058+00:00
-- url     : https://prove2.me/submissions/92d7b1bf-045a-4ba3-b20c-7efc584a8894

import Mathlib
import Definitions.hex_e0.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFormalGroupCoboundaryHomogeneous
import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_7d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFormalGroupCoboundaryHomogeneousStatement
import Theorems.hex_70.hex_58.Thm_GlobalTheory_homog_cob_addLaw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (d N : ℕ), (∀ f : MvPowerSeries (Fin d) R, (∀ α : Fin d →₀ ℕ, α.degree ≠ N → coeff α f = 0) → ∀ γ : Fin d ⊕ Fin d →₀ ℕ, γ.degree ≠ N → coeff γ (cob1 (addLaw R d) f) = 0) ∧ (∀ c : MvPowerSeries (Fin d ⊕ Fin d) R, (∀ α : Fin d ⊕ Fin d →₀ ℕ, α.degree ≠ N → coeff α c = 0) → ∀ γ : Fin d ⊕ (Fin d ⊕ Fin d) →₀ ℕ, γ.degree ≠ N → coeff γ (cob2 (addLaw R d) c) = 0) ∧ (∀ (c : MvPowerSeries (Fin d ⊕ Fin d) R) (γ : Fin d ⊕ Fin d →₀ ℕ), coeff γ (swap c) = coeff (γ.mapDomain Sum.swap) c) ∧ ∀ (f : MvPowerSeries (Fin d) R) (β : Fin d →₀ ℕ) (i : Fin d), β ≠ 0 → coeff (β.mapDomain Sum.inl + Finsupp.single (Sum.inr i) 1) (cob1 (addLaw R d) f) = ((β i + 1 : ℕ) : R) * coeff (β + Finsupp.single i 1) f := by
  first | exact @GlobalTheory.homog_cob_addLaw | exact GlobalTheory.homog_cob_addLaw | (intros; apply GlobalTheory.homog_cob_addLaw <;> assumption)
end _root_.GlobalTheory.T
