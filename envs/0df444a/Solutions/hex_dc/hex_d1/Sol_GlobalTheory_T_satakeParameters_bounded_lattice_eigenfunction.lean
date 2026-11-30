-- Prove2me | solution 1 for GlobalTheory.T.satakeParameters_bounded_lattice_eigenfunction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:15:44.351214+00:00
-- url     : https://prove2.me/submissions/8f5454d1-b839-40c4-b2bc-1f72eb2b1d29

import Mathlib
import Definitions.hex_66.hex_46.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SatakeParametersBoundedLatticeEigenfunction
import Definitions.hex_b0.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FiniteResidueFieldPadicInt
import Definitions.hex_3e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SatakeParametersBoundedLatticeEigenfunctionStatement
import Theorems.hex_aa.hex_59.Thm_GlobalTheory_SatakeBound_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LatHecke
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Finite (IsLocalRing.ResidueField O)] [Field K] [Algebra O K] [IsFractionRing O K] (r : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (φ : Lat O K r → E) (α : Multiset ℂ) (C : ℝ), α.card = r → φ ≠ 0 → (∀ L, ‖φ L‖ ≤ C) → (∀ k ≤ r, ∀ L, heckeElem k φ L = ((((qRes O : ℝ) ^ ((k : ℝ) * ((r : ℝ) - k) / 2) : ℝ) : ℂ) * α.esymm k) • φ L) → ∀ a ∈ α, ‖a‖ ≤ (qRes O : ℝ) ^ (((r : ℝ) - 1) / 2) := by
  first | exact @GlobalTheory.SatakeBound.main | exact GlobalTheory.SatakeBound.main | (intros; apply GlobalTheory.SatakeBound.main <;> assumption)
end _root_.GlobalTheory.T
