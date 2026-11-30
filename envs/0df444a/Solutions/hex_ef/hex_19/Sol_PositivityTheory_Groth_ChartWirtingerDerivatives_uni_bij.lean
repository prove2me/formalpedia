-- Prove2me | solution 1 for PositivityTheory.Groth.ChartWirtingerDerivatives.uni_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:52:31.353871+00:00
-- url     : https://prove2.me/submissions/9db73c05-0ce4-4bd6-8627-453888be84aa

import Mathlib
import Definitions.hex_9e.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_ProdList
import Definitions.hex_d3.hex_03.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_TriSupportedLe
import Theorems.hex_cf.hex_73.Thm_PositivityTheory_Groth_ChartWirtingerDerivatives_uni_inj
import Theorems.hex_67.hex_c1.Thm_PositivityTheory_Groth_ChartWirtingerDerivatives_uni_exists
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open PositivityTheory PositivityTheory.Groth PositivityTheory.Groth.ChartWirtingerDerivatives
namespace PositivityTheory.Groth.ChartWirtingerDerivatives
theorem _root_.solution {M I C : Type*} (L : M ≃ I) (c : M → C) (w : M → ℕ) (b : C → ℕ) (f : M → I →₀ ℤ)
    (hb : ∀ m, w m ≤ b (c m)) (h1 : ∀ m, f m (L m) = 1)
    (hlt : ∀ m n, f m (L n) ≠ 0 → c m = c n ∧ (m = n ∨ w m < w n)) :
    Function.Bijective (Finsupp.linearCombination ℤ f) := by
  refine ⟨uni_inj L w f h1 (fun m n hf => (hlt m n hf).2), ?_⟩
  have hrange : ∀ i, Finsupp.single i (1 : ℤ) ∈ LinearMap.range (Finsupp.linearCombination ℤ f) := by
    intro i
    obtain ⟨a, -, ha⟩ := uni_exists L c w b f hb h1 hlt (L.symm i)
    rw [Equiv.apply_symm_apply] at ha
    exact LinearMap.mem_range.2 ⟨a, ha⟩
  intro g
  have hg : g ∈ LinearMap.range (Finsupp.linearCombination ℤ f) := by
    refine Finsupp.induction_linear g ?_ ?_ ?_
    · exact Submodule.zero_mem _
    · intro x y hx hy
      exact Submodule.add_mem _ hx hy
    · intro i r
      have hmem := Submodule.smul_mem _ r (hrange i)
      rwa [Finsupp.smul_single, smul_eq_mul, mul_one] at hmem
  exact LinearMap.mem_range.1 hg
end PositivityTheory.Groth.ChartWirtingerDerivatives
