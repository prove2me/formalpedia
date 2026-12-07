-- Prove2me | Theorems.hex_08.hex_0f.Thm_GlobalTheory_CoordPowScale_map_pi_coord_eq_pow_smul
-- name    : GlobalTheory.CoordPowScale.map_pi_coord_eq_pow_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:34:38.256984+00:00
-- url     : https://prove2.me/theorems/080f1e67-7bb5-5756-af26-bb601dcd9e22
-- title:
--   Coord Pow Scale: map pi coord eq pow smul
-- statement:
--   The Coord Pow Scale construction uses the map pi coord eq pow smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PiMeasureMapScaling.lean#L20-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PiMeasureMapScaling.lean#L20-L36

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_07.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalDomainClosure
import Definitions.hex_82.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiMeasureMapScaling
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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

theorem GlobalTheory.CoordPowScale.map_pi_coord_eq_pow_smul :
    ∀ {α : Type} [MeasurableSpace α] (ν : Measure α) [SigmaFinite ν] (f : α → α), Measurable f →
      ∀ c : ENNReal, c ≠ ⊤ →
  ν.map f = c • ν → ∀ k : ℕ, (Measure.pi fun _ : Fin k => ν).map (fun v i => f (v i)) =
    c ^ k • Measure.pi fun _ : Fin k => ν := by sorry
