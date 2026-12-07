-- Prove2me | Theorems.hex_47.hex_5c.Thm_GlobalTheory_CoordPowScale_sigmaFinite_smul_of_ne_top
-- name    : GlobalTheory.CoordPowScale.sigmaFinite_smul_of_ne_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:34:06.920904+00:00
-- url     : https://prove2.me/theorems/475c7589-cb60-5e3b-8154-ac98f89fb3d6
-- title:
--   Coord Pow Scale: sigma Finite smul of ne top
-- statement:
--   The Coord Pow Scale construction uses the sigma Finite smul of ne top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PiMeasureMapScaling.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PiMeasureMapScaling.lean#L14-L18

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_07.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalDomainClosure
import Definitions.hex_82.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiMeasureMapScaling
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.CoordPowScale

theorem GlobalTheory.CoordPowScale.sigmaFinite_smul_of_ne_top {α : Type} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ]
    {c : ENNReal} (hc : c ≠ ⊤) : SigmaFinite (c • μ) := by sorry
