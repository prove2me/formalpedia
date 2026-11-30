-- Prove2me | solution 1 for GlobalTheory.ThetaRank.ClassDat.exists_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:24:04.607215+00:00
-- url     : https://prove2.me/submissions/9c61a102-6a1c-4d31-a2f0-ce1f7d63e94a

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_65.hex_51.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_ThetaSeriesDatumMemLevelTypeForms
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplexRationalTmulCoord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.ThetaRank
attribute [instance] ClassDat.grp ClassDat.acg ClassDat.modK ClassDat.modA ClassDat.tow
open GlobalTheory.ThetaRank.ClassDat
variable {A K M W : Type} [CommRing A] [Field K] [Algebra A K] [AddCommGroup M] [Module A M]
  [AddCommGroup W] [Module A W] (C : ClassDat A K M W)
namespace GlobalTheory.ThetaRank.ClassDat
theorem _root_.solution [IsDomain A] [CharZero A] [CharZero K] {Λ : Submodule A M} {θ : M →ₗ[A] W}
    (h : C.ClassSum Λ θ) {f : M} (hf : f ∈ Λ) : ∃ c : A, c ≠ 0 ∧ c • θ f ∈ C.thetaReps := by
  classical
  obtain ⟨hfin, hlat, hsum⟩ := h
  have hpos : ∀ h, Nat.card (C.Gam h) ≠ 0 := fun h => by
    haveI := hfin h
    exact Nat.card_pos.ne'
  refine ⟨∏ h ∈ C.reps, ((Nat.card (C.Gam h) : ℕ) : A),
    Finset.prod_ne_zero_iff.2 fun h _ => Nat.cast_ne_zero.2 (hpos h), ?_⟩
  rw [hsum, Finset.smul_sum]
  refine Submodule.sum_mem _ fun h hh => ?_
  rw [← Finset.prod_erase_mul _ _ hh, mul_smul]
  refine Submodule.smul_mem _ _ ?_
  rw [← map_smul, ← algebraMap_smul K, map_natCast, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (hpos h)), one_smul]
  exact Submodule.subset_span ⟨h, hh, _, (hlat f).1 hf h, rfl⟩
end GlobalTheory.ThetaRank.ClassDat
