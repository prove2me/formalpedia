-- Prove2me | solution 1 for GlobalTheory.JointHarm.fischer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:33:10.056034+00:00
-- url     : https://prove2.me/submissions/55952e9c-6928-4400-bd2c-9deda27ec315

import Mathlib
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop
import Definitions.hex_60.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineKroneckerRightMatrixConjTranspose
import Theorems.hex_f7.hex_aa.Thm_GlobalTheory_JointHarm_exists_orth
import Theorems.hex_e3.hex_9a.Thm_GlobalTheory_JointHarm_upOp_homog
import Theorems.hex_41.hex_0f.Thm_GlobalTheory_JointHarm_dnOp_homog
import Theorems.hex_f0.hex_49.Thm_GlobalTheory_JointHarm_parts_omAct
import Theorems.hex_be.hex_2a.Thm_GlobalTheory_JointHarm_inner_upOp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
open GlobalTheory GlobalTheory.JointHarm
variable {p q r s : ℕ}
namespace GlobalTheory.JointHarm
theorem _root_.solution {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Pol p q r s →ₗ[ℂ] H} (hι : IsFockIP ι) (hinj : Function.Injective ι)
    (S : Set (Matrix (Ln p q r s) (Ln p q r s) ℂ)) (hS : ∀ M ∈ S, Odd' M)
    (hS' : ∀ M ∈ S, ∃ N ∈ S, M = N.conjTranspose) (d : ℕ) (K R : Set (Pol p q r s))
    (hK : ∀ P, (∀ M ∈ S, minusPart (omAct p q r s M) P = 0) → P ∈ K)
    (hR : ∀ P, P ∈ R ↔ ∃ Q ∈ homog (Ln p q r s) d, ∃ M ∈ S, P = plusPart (omAct p q r s M) Q) :
    homog (Ln p q r s) (d + 2) =
      (homog (Ln p q r s) (d + 2) ⊓ Submodule.span ℂ K) ⊔ Submodule.span ℂ R := by
  have hle : Submodule.span ℂ R ≤ homog (Ln p q r s) (d + 2) := by
    refine Submodule.span_le.2 fun P hP => ?_
    obtain ⟨Q, hQ, M, hM, rfl⟩ := (hR P).1 hP
    rw [(parts_omAct (hS M hM) Q).1]
    exact upOp_homog M d Q hQ
  refine le_antisymm (fun P hP => ?_) (sup_le inf_le_left hle)
  have := Submodule.finiteDimensional_of_le hle
  obtain ⟨u, hu, ho⟩ := exists_orth ι (Submodule.span ℂ R) P
  have hh := Submodule.sub_mem _ hP (hle hu)
  rw [← sub_add_cancel P u]
  refine Submodule.add_mem_sup ⟨hh, Submodule.subset_span (hK _ fun M hM => ?_)⟩ hu
  obtain ⟨N, hN, rfl⟩ := hS' M hM
  rw [(parts_omAct (hS _ hM) _).2]
  have h1 := ho _ (Submodule.subset_span ((hR _).2
    ⟨_, dnOp_homog N.conjTranspose (d + 2) _ hh, N, hN, rfl⟩))
  rw [(parts_omAct (hS _ hN) _).1, inner_upOp hι (hS _ hN), neg_eq_zero, inner_self_eq_zero] at h1
  exact hinj (h1.trans (map_zero ι).symm)
end GlobalTheory.JointHarm
