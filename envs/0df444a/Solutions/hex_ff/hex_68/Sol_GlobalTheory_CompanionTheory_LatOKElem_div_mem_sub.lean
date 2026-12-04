-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatOKElem.div_mem_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:30:06.400585+00:00
-- url     : https://prove2.me/submissions/75752d1d-29c7-4a6a-9084-9e881371454b

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_9a.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegerMemLatticeSubBound
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr
import Theorems.hex_d3.hex_3d.Thm_GroundTheory_PAdicHodge_IsAdicSum_sub
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
open Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatOKElem
variable {W B : Type} [CommRing W] [CommRing B] [Algebra ℚ B] (f : W →+* B) (ξ : W)
namespace GlobalTheory.CompanionTheory.LatOKElem
theorem _root_.solution (l M c : ℕ) (hl : l ≠ 0) (hM : 2 * c ≤ M) :
    ((l : ℚ) ^ (2 * c))⁻¹ • f ξ ∈ sub f ξ l M := by
  have hlq : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hl
  have e : ((l : ℚ) ^ (2 * c))⁻¹ • f ξ = (l : B) ^ (M - 2 * c) * dpE f ξ l M 1 := by
    have h1 : (l : B) = algebraMap ℚ B (l : ℚ) := (map_natCast _ l).symm
    rw [dpE, η, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_one, h1, ← map_pow,
      Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← map_mul]
    congr 2
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hM
    rw [Nat.add_sub_cancel_left, pow_add]
    field_simp
  rw [e]
  exact (sub f ξ l M).mul_mem ((sub f ξ l M).pow_mem (natCast_mem _ l) _)
    (Subring.subset_closure (Or.inr ⟨1, rfl⟩))
end GlobalTheory.CompanionTheory.LatOKElem
