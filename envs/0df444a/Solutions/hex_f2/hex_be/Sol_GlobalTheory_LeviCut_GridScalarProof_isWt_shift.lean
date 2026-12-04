-- Prove2me | solution 1 for GlobalTheory.LeviCut.GridScalarProof.isWt_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T21:43:43.093285+00:00
-- url     : https://prove2.me/submissions/fd7be8bb-f0d6-4175-b280-a285bab81ebe

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_9b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectorGridScalarOfProjectorScalar
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open GlobalTheory.LeviCut
noncomputable section
open GlobalTheory GlobalTheory.LeviCut GlobalTheory.LeviCut.GridScalarProof
variable {V : Type} [AddCommGroup V] [Module ℚ V]
namespace GlobalTheory.LeviCut.GridScalarProof
theorem _root_.solution {N : ℕ} {e : ℕ → ℕ → Module.End ℚ V} (he : GlRel N e) {c d : ℕ} (hc : c < N) (hd : d < N)
    {μ : ℕ → ℤ} {x : V} (hx : IsWt N e μ x) :
    IsWt N e (fun k => μ k + ((if k = c then 1 else 0) - (if k = d then 1 else 0))) (e c d x) := by
  intro k hk
  have h := congrArg (fun f : Module.End ℚ V => f x) (he k k c d hk hk hc hd)
  simp only [LinearMap.sub_apply, Module.End.mul_apply] at h
  rw [sub_eq_iff_eq_add] at h
  rw [h, hx k hk, map_smul]
  by_cases hkc : k = c <;> by_cases hkd : k = d
  · subst hkc; subst hkd; simp
  · subst hkc; simp [hkd, Ne.symm hkd]; module
  · subst hkd; simp [hkc]; module
  · simp [hkc, hkd, Ne.symm hkd]
end GlobalTheory.LeviCut.GridScalarProof
