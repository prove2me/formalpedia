-- Prove2me | Theorems.hex_26.hex_83.Thm_GlobalTheory_TrIdem_conv_normInd_self
-- name    : GlobalTheory.TrIdem.conv_normInd_self
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:28:02.901367+00:00
-- url     : https://prove2.me/theorems/26830afc-f4a2-573b-a381-88557ed9a1e5
-- title:
--   Tr Idem: conv norm Ind self
-- statement:
--   The Tr Idem construction uses the conv norm Ind self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GroupConvolutionNormalizedIndicatorSelf.lean#L19-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GroupConvolutionNormalizedIndicatorSelf.lean#L19-L53

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_49.hex_45.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ExponentSeparation
import Definitions.hex_60.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralMulRightOfCompact
import Definitions.hex_db.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelFamOfNotMem
import Definitions.hex_63.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GroupConvolutionNormalizedIndicatorSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.TrIdem
noncomputable section
open GlobalTheory GlobalTheory.TrIdem

theorem GlobalTheory.TrIdem.conv_normInd_self (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] (H : Subgroup G)
    (hHo : IsOpen (H : Set G)) (hHc : IsCompact (H : Set G)) :
    conv μ (normInd μ (H : Set G)) (normInd μ (H : Set G)) = normInd μ (H : Set G) := by sorry
