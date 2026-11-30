-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AlmostFinite.BS.cyclic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:50:12.762569+00:00
-- url     : https://prove2.me/submissions/da1e94c8-68aa-4130-84bd-f1ae375fd221

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_a5.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlmostFiniteModuleBoundedTorsion
import Theorems.hex_54.hex_94.Thm_GlobalTheory_CompanionTheory_AlmostFinite_BS_of_pow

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
variable {I : Ideal R} {c : R}
namespace GlobalTheory.CompanionTheory.AlmostFinite
namespace BS
theorem _root_.solution (hI : I.IsPrime) (hc : c ∉ I)
    (hv : ∀ x : R, x ∉ I → ∃ n : ℕ, c ^ n ∈ Ideal.span {x} ⊔ I)
    (hs : ∀ x : R, (∀ n : ℕ, x ∈ Ideal.span {c ^ n} ⊔ I) → x ∈ I)
    {M : Type w} [AddCommGroup M] [Module R M] (hM : ∀ i ∈ I, ∀ x : M, i • x = 0)
    (m : M) (hm : ∀ x : M, ∃ r : R, x = r • m) : BS c M := by
  by_cases hJ : ∀ t : R, t • m = 0 → t ∈ I
  · refine ⟨0, ?_, ?_⟩
    · intro x n hx
      obtain ⟨r, rfl⟩ := hm x
      rw [smul_smul] at hx
      rcases hI.mem_or_mem (hJ _ hx) with h | h
      · exact absurd (hI.mem_of_pow_mem _ h) hc
      · simp [hM r h m]
    · intro x hx
      obtain ⟨r, rfl⟩ := hm x
      have hr : r ∈ I := by
        refine hs r (fun n => ?_)
        obtain ⟨y, hy⟩ := hx n
        obtain ⟨s, rfl⟩ := hm y
        rw [smul_smul] at hy
        have h0 : (r - c ^ n * s) ∈ I := hJ _ (by rw [sub_smul, hy, sub_self])
        have h1 : r = c ^ n * s + (r - c ^ n * s) := by ring
        rw [h1]
        exact Submodule.add_mem_sup (Ideal.mem_span_singleton'.2 ⟨s, mul_comm _ _⟩) h0
      simp [hM r hr m]
  · push Not at hJ
    obtain ⟨t, ht, htI⟩ := hJ
    obtain ⟨n, hn⟩ := hv t htI
    obtain ⟨a, ha, i, hi, hai⟩ := Submodule.mem_sup.1 hn
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    refine BS.of_pow n (fun x => ?_)
    obtain ⟨r, rfl⟩ := hm x
    rw [smul_comm, ← hai, add_smul, mul_smul, ht, smul_zero, hM i hi m, add_zero, smul_zero]
end BS
end GlobalTheory.CompanionTheory.AlmostFinite
