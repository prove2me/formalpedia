-- Prove2me | solution 1 for GlobalTheory.T.zonalInt_mul_KO_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:21:13.277749+00:00
-- url     : https://prove2.me/submissions/cf499ccb-5f67-4442-8258-6ef13bf2e853

import Mathlib
import Definitions.hex_65.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ZonalIntBiInvariant
import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ZonalIntBiInvariantStatement
import Theorems.hex_82.hex_03.Thm_GlobalTheory_ZonalBi_zonalInt_biInvariant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (N : ℕ) [MeasurableSpace (GL (Fin N) k)] [BorelSpace (GL (Fin N) k)] (μK : Measure (GL (Fin N) k)) [μK.IsHaarMeasure], μK (KO k (Fin N)) = 1 → ∀ ψ : GL (Fin N) k → ℂ, (∀ g, ∀ x ∈ KO k (Fin N), ψ (g * x) = ψ g) → ∀ κ ∈ KO k (Fin N), ∀ m, zonalInt μK ψ (κ * m) = zonalInt μK ψ m ∧ zonalInt μK ψ (m * κ) = zonalInt μK ψ m := by
  first | exact @GlobalTheory.ZonalBi.zonalInt_biInvariant | exact GlobalTheory.ZonalBi.zonalInt_biInvariant | (intros; apply GlobalTheory.ZonalBi.zonalInt_biInvariant <;> assumption)
end _root_.GlobalTheory.T
