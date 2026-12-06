-- Prove2me | Theorems.hex_41.hex_24.Thm_GlobalTheory_CompanionTheory_Ar_Top_chain_tower
-- name    : GlobalTheory.CompanionTheory.Ar.Top.chain_tower
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:51:34.098252+00:00
-- url     : https://prove2.me/theorems/4124a354-2057-5937-b0b6-b111078221c4
-- title:
--   Top: chain tower
-- statement:
--   The Top construction uses the chain tower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/TowerWeilInputsCombined.lean#L22-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/TowerWeilInputsCombined.lean#L22-L53

import Mathlib
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_a7.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagVarietyBoundaryDimensionDropStatement
import Definitions.hex_fb.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TestHeightBoundStatement
import Definitions.hex_be.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagHeightLabelInvariantStatement
import Definitions.hex_a9.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagHeightTestBoundStatement
import Definitions.hex_9e.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_MeanSlopeProportionalVolumeStatement
import Definitions.hex_4f.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TowerT2Statement
import Definitions.hex_4d.hex_37.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TowerTheoremBStatement
import Definitions.hex_eb.hex_62.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TowerTheoremBAveragedStatement
import Definitions.hex_ee.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TowerWeilTheoremStatement
import Definitions.hex_d8.hex_99.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TowerI3OfSemipositiveNefStatement
import Definitions.hex_00.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagHeightI9PropertiesStatement
import Definitions.hex_88.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TowerT1LimitStatement
import Definitions.hex_f1.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DivSuppArithHolds
import Definitions.hex_ca.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueRationalStatementStatement
import Definitions.hex_54.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TowerWeilInputsCombined
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top

theorem GlobalTheory.CompanionTheory.Ar.Top.chain_tower : PB.FlagHeight → PB.Inputs → SuccessiveMinimaLowerBound → SuccessiveMinimaUpperBound →
    GroundTheory.Heights₂.Heights.AntisymPerturbation.Statement → GroundTheory.Heights₂.Heights.LowerBoundFree.GrassmannianHeightZTwo.Statement →
    ∀ II : IntersectionSystem, IsFullIntersectionSystem II → ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ)
    [Nonempty Ψ] (T : RootTower Ψ N) (frob : ℕ → Ψ → ℕ → Ψ ⊕ Ψ) (C C' rd Lval : ℝ), 0 ≤ C → 0 ≤ C' → 1 ≤ rd →
    FrobShape frob → T.Proportional → T.I1 II → T.I2 II → T.A1 → T.ModelNefStatement → T.M2 → T.ANef → T.I5 II → T.I6 II →
    T.I7 → T.I8 II (hhFl Ψ N II) → T.Prop6 II frob → T.PropA II → T.PropF II C' rd Lval → T.VolEq →
    T.SlopeLower II C rd Lval → T.T1 II ∧ T.ThmB II (hhFl Ψ N II) ∧ T.T2 II (2 * C + 3 * C' + 5) rd Lval ∧
      T.MeanSlope II (2 * C + 3 * C' + 5) rd Lval := by sorry
