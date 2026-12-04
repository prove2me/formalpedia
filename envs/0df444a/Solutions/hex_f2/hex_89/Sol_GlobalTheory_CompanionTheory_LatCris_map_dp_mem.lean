-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatCris.map_dp_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:39:56.055702+00:00
-- url     : https://prove2.me/submissions/5d28725f-d308-4b9f-b0e1-6f478b07ffca

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_7e.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AcrisMemLatticeSub
import Theorems.hex_96.hex_f5.Thm_GlobalTheory_CompanionTheory_LatCris_eq_of_factorial_mul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_d3.hex_3d.Thm_GroundTheory_PAdicHodge_IsAdicSum_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatCris
variable {W A B C : Type} [CommRing W] [CommRing A] [Algebra W A] [CommRing B] [Algebra ℚ B]
  [CommRing C] [Algebra ℚ C]
namespace GlobalTheory.CompanionTheory.LatCris
theorem _root_.solution (T : A →+* B) (g : B →+* C) (f : W →+* C)
    (hf : ∀ w, g (T (algebraMap W A w)) = f w) (ξ : W) {l : ℕ} (hl : l ≠ 0) (M n : ℕ) {d : A}
    (hd : (n.factorial : A) * d = algebraMap W A ξ ^ n) : g (T d) ∈ sub f ξ l M := by
  have h1 : (n.factorial : B) * T d = T (algebraMap W A ξ) ^ n := by
    rw [← map_pow, ← hd, map_mul, map_natCast]
  have h2 : g (T d) = (l : C) ^ (M * n) * dpE f ξ l M n := by
    rw [eq_of_factorial_mul hl M n h1, map_mul, map_pow, map_natCast, dpE, η, map_rat_smul, map_pow,
      map_rat_smul, hf]
  rw [h2]
  exact mul_mem (pow_mem (natCast_mem _ l) _) (Subring.subset_closure (Or.inr ⟨n, rfl⟩))
end GlobalTheory.CompanionTheory.LatCris
