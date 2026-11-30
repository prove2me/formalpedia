-- Prove2me | Theorems.hex_09.hex_8e.Thm_GlobalTheory_FockCompare_Chart_real_iota
-- name    : GlobalTheory.FockCompare.Chart.real_iota
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:36:48.640152+00:00
-- url     : https://prove2.me/theorems/098eb4fa-0222-422a-8fe3-c1fa2b48662e
-- title:
--   Chart: real iota
-- statement:
--   The Chart construction uses the real iota property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsTopologicalRingAE.lean#L125-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsTopologicalRingAE.lean#L125-L126

import Mathlib
import Definitions.hex_57.hex_16.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedKfin
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_ab.hex_13.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasSign
import Definitions.hex_47.hex_64.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FockOrthogonalDecomposition
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct ContDiff ComplexOrder
open GlobalTheory GlobalTheory.FockCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.IndefiniteRowSideFullHecke.FockOrthogonalDecomposition
variable {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ AE D}

theorem GlobalTheory.FockCompare.Chart.real_iota (h : Chart θ σ) (V W : HSp D) (z : RW V W) : IsRealW V W (iotaW σ V W z) := by sorry
