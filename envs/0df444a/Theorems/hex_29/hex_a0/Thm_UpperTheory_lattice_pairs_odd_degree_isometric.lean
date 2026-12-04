-- Prove2me | Theorems.hex_29.hex_a0.Thm_UpperTheory_lattice_pairs_odd_degree_isometric
-- name    : UpperTheory.lattice_pairs_odd_degree_isometric
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:28:43.010628+00:00
-- url     : https://prove2.me/theorems/29a0a3b2-7e1c-5375-9958-30e82e9faa79
-- title:
--   Upper Theory: lattice pairs odd degree isometric
-- statement:
--   The Upper Theory construction uses the lattice pairs odd degree isometric property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/OrbitLabellings/LatticePairsOddDegreeIsometric.lean#L69-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/OrbitLabellings/LatticePairsOddDegreeIsometric.lean#L69-L87

import Mathlib
import Definitions.hex_f2.hex_96.Def_Development_AutomorphicArithmetic_OrbitLabellings_ColDefs
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_ee.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsConstantCoeffOne
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_fd.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SubstUnitaryLogarithmicCoordinatesStatement
import Definitions.hex_1b.hex_be.Def_Development_AutomorphicArithmetic_OrbitLabellings_ExistsUnitQuotientOfNormOneUnramifiedUltrametric
import Definitions.hex_2d.hex_a7.Def_Development_AutomorphicArithmetic_OrbitLabellings_IntegralMvExpSumLogSOfOddPeriod
import Definitions.hex_f0.hex_a4.Def_Development_AutomorphicArithmetic_OrbitLabellings_StdSeriesOrbitCoordinateChangeOfOddInert
import Definitions.hex_0e.hex_8c.Def_Development_AutomorphicArithmetic_OrbitLabellings_LatticePairsOddDegreeIsometric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd UpperTheory.G2 Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual phFF)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)
open UpperTheory.LinearSubstitutionRepresentatives

theorem UpperTheory.lattice_pairs_odd_degree_isometric :
    ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Formalism.L2.Ker.Base D cc δ) (χ : IdE D → ℂ) (p : ℕ) [Fact p.Prime]
    (lam : Qbar →+* ℂ_[p]), HostAt B χ p lam → 5 ≤ p → IsResidueClassZero D p → ∀ [NeZero (nP D p)], Odd (nP D p) →
    ∀ (N N' : ℕ) (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E))
    (P : D.what₂.Tau → Matrix (Fin N) (Fin N) D.host.E) (P' : D.what₂.Tau → Matrix (Fin N') (Fin N') D.host.E),
    admitted D N N' L L' → StdBases D lam L P → StdBases D lam L' P' →
    ∀ G, IsComb D B.tor (B.eNat χ) lam L L' G → HasThetaProductForm p (nP D p) (posPl D p) (stdSer D lam (fun _ => 1) P P' G) := by sorry
