-- Prove2me | Theorems.hex_45.hex_bb.Thm_Formalism_L2_SG_Pf_Meas_muA_map_toHA
-- name    : Formalism.L2.SG.Pf.Meas.muA_map_toHA
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:21:43.132904+00:00
-- url     : https://prove2.me/theorems/45bbb674-44d9-5e4f-b1f9-faa23f0d1bed
-- title:
--   Meas: mu A map to HA
-- statement:
--   The Meas construction uses the mu A map to HA property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/MultiplicityGExists.lean#L553-L569
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/MultiplicityGExists.lean#L553-L569

import Mathlib
import Definitions.hex_94.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_MExistsCut
import Definitions.hex_25.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_AdelicIsomorphismStatement
import Definitions.hex_b8.hex_d5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NumFieldHosCountable
import Definitions.hex_99.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_MeasCore
import Definitions.hex_3a.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_MeasInfCut
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_35.hex_e9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_MultiplicityGExists
import Theorems.hex_72.hex_33.Thm_Formalism_FrobeniusOrbits_Discr_finrank_two
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Topology
open scoped TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Topology
open scoped TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Topology
open scoped TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Topology
open scoped TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Topology
open scoped TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Topology
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Meas
open Formalism.L2.SG.Measures Formalism.L2.SG.AdBridge Formalism.L2.SG.MExistsCut Formalism.IndefR.Eqv.G5
variable (I : Formalism.MainNotions.S.AutInst) (hb : AdBridgeIso I)
variable (μf : Measure I.Gf) [μf.IsHaarMeasure] [SigmaFinite μf]

theorem Formalism.L2.SG.Pf.Meas.muA_map_toHA :
    (I.muA μf).map (toHA I hb) =
      (((Formalism.L2.SG.ProjRows.muInf I).map (toInfI I hb)).prod (μf.map (toFinI I hb))).map
        (sA I.cm.sig I.J (finrank_two I)).symm := by sorry
