-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AlmostFinite.BS.of_submodule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:42:54.869147+00:00
-- url     : https://prove2.me/submissions/f75c3233-c143-411b-8d3f-f1e726d3b695

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_a5.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlmostFiniteModuleBoundedTorsion
import Theorems.hex_9b.hex_35.Thm_GlobalTheory_CompanionTheory_AlmostFinite_BS_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AlmostFinite
universe w
variable {R : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.AlmostFinite
namespace BS
theorem _root_.solution {c : R} {M : Type w} [AddCommGroup M] [Module R M] (N : Submodule R M)
    (a : ℕ) (hN : ∀ x : M, c ^ a • x ∈ N) (h : BS c N) : BS c M := by
  obtain ⟨k, t, s⟩ := h
  refine ⟨k + a, ?_, ?_⟩
  · intro x n hx
    have h0 : c ^ n • (⟨_, hN x⟩ : N) = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_smul, Submodule.coe_zero]
      rw [smul_comm, hx, smul_zero]
    have h1 := congrArg Subtype.val (t _ _ h0)
    simp only [Submodule.coe_smul, Submodule.coe_zero] at h1
    rw [pow_add, mul_smul, h1]
  · intro x hx
    have h1 := congrArg Subtype.val (s ⟨_, hN x⟩ (fun n => by
      obtain ⟨y, hy⟩ := hx n
      refine ⟨⟨_, hN y⟩, Subtype.ext ?_⟩
      simp only [Submodule.coe_smul]
      rw [hy, smul_comm]))
    simp only [Submodule.coe_smul, Submodule.coe_zero] at h1
    rw [pow_add, mul_smul, h1]
end BS
end GlobalTheory.CompanionTheory.AlmostFinite
