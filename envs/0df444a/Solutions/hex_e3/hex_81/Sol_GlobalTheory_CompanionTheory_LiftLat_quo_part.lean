-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LiftLat.quo_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:04:47.416999+00:00
-- url     : https://prove2.me/submissions/59194e6a-d82a-404f-a7a0-3db9f6750120

import Mathlib
import Definitions.hex_37.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BasisB
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_7b.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlmostFiniteModuleBoundedTorsionStatement
import Definitions.hex_25.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InverseLimitCohomologyComparisonStatement
import Definitions.hex_82.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SheafFiltrationProperty
import Definitions.hex_9d.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftPOfBounds
import Theorems.hex_44.hex_15.Thm_GlobalTheory_CompanionTheory_LiftLat_pull_sqLe_toSq
import Theorems.hex_f1.hex_71.Thm_GlobalTheory_CompanionTheory_LiftLat_gen_quo
import Theorems.hex_9d.hex_8a.Thm_GlobalTheory_CompanionTheory_LiftLat_mem_some
import Theorems.hex_94.hex_cb.Thm_GlobalTheory_LogCris_Thick_pdPow_zero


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LiftLat
variable {b : Base} {L : b.Fun} (Q : ObjectProperty (Thick L))
namespace GlobalTheory.CompanionTheory.LiftLat
theorem _root_.solution (c : b.R) (r : ℤ)
    (hT : ∀ (T : Q.FullSubcategory) (x : (sP Q).A.obj T), c • x ∈ (sFil Q r).S T → x ∈ (sFil Q r).S T) (j k : ℕ)
    (h1 : ∀ (x : HQ Q 0 r (j + 1)) (n : ℕ), c ^ n • x = 0 → c ^ k • x = 0)
    (h2 : ∀ x : HQ Q 0 r j, (∀ n : ℕ, ∃ y, x = c ^ n • y) → c ^ k • x = 0)
    (h3 : ∀ x : ℕ → HQ Q 0 r j, (∀ n, ∃ y, x (n + 1) - x n = c ^ n • y) →
      ∃ z : HQ Q 0 r j, ∀ n, ∃ y, z - c ^ k • x n = c ^ n • y)
    (z : HO Q j) (hz : ∀ n, redM Q (some r) (c ^ n) j z = 0) : c ^ k • quoM Q r j z = 0 := by
  have hle : ∀ (n : ℕ) T, (sFil Q r).S T ≤ (stdI Q (some r) (c ^ n)).S T := fun n T => le_sup_left
  refine gen_quo c (sFil Q 0) (sFil Q r) (fun T => T.obj.pdPow_zero) (fun n => stdI Q (some r) (c ^ n)) hle
    (stdI_le Q (some r) c) (fun n T x => mem_some Q r _ T x) hT j k h1 h2 h3 _ fun n => ?_
  exact (pull_sqLe_toSq (fun T => T.obj.pdPow_zero) (fun _ => rfl) (fun T => le_top) (hle n) j z).trans (hz n)
end GlobalTheory.CompanionTheory.LiftLat
