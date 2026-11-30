-- Prove2me | Theorems.hex_26.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_GenFl_linearIndependent_colFrame
-- name    : GlobalTheory.CompanionTheory.Ar.PB.FMX.GenFl.linearIndependent_colFrame
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:50:10.077628+00:00
-- url     : https://prove2.me/theorems/26014973-c3b7-5cc9-b416-d4708c16e177
-- title:
--   Gen Fl: linear Independent col Frame
-- statement:
--   The Gen Fl construction uses the linear Independent col Frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HodgeCptFrameDivisorFormula.lean#L46-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HodgeCptFrameDivisorFormula.lean#L46-L62

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_e5.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GenUIsGenFam
import Definitions.hex_a3.hex_77.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagFramesGenericModelLeftStatement
import Definitions.hex_db.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TensorEquivOfBasisExtensionStatement
import Definitions.hex_ea.hex_88.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagBundleUnderEquivStatement
import Definitions.hex_7e.hex_34.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GMatIsGenericFlag
import Definitions.hex_d1.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LatticePullSplitInjectionStatement
import Definitions.hex_f6.hex_42.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptLatticeBaseChangeStatement
import Definitions.hex_d3.hex_58.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_InChartIffOfDominatesStatement
import Definitions.hex_4f.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoordinateTieTransferStatement
import Definitions.hex_1e.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptMorphismCompatStatement
import Definitions.hex_aa.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptDescentGenericPointStatement
import Definitions.hex_2d.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsGenFamRevInvSubfamilyStatement
import Definitions.hex_f9.hex_96.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsGenericTriangularFactorizationStatement
import Definitions.hex_09.hex_23.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsGenFamAlgebraicIndependentFinrankStatement
import Definitions.hex_18.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameDivisorFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.GenFl
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.PB.FMX.GenFl

theorem GlobalTheory.CompanionTheory.Ar.PB.FMX.GenFl.linearIndependent_colFrame {G M : Type} [Field G] [AddCommGroup M] [Module G M] {r : ℕ} {e : Fin r → M}
    (he : LinearIndependent G e) (B : Matrix (Fin r) (Fin r) G) (hu : IsUnit B.det) :
    LinearIndependent G (colFrame e B) := by sorry
