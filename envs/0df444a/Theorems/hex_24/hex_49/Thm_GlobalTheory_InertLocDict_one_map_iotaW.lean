-- Prove2me | Theorems.hex_24.hex_49.Thm_GlobalTheory_InertLocDict_one_map_iotaW
-- name    : GlobalTheory.InertLocDict.one_map_iotaW
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:26:18.416469+00:00
-- url     : https://prove2.me/theorems/24491056-44b5-5d23-964d-2c98eaf71598
-- title:
--   Inert Loc Dict: one map iota W
-- statement:
--   The Inert Loc Dict construction uses the one map iota W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalDictionaryInertPlace.lean#L49-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalDictionaryInertPlace.lean#L49-L54

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_2a.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicMatrixTrivialOffInertPlaceUnitaryAtPlace
import Definitions.hex_43.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemAdelicLatticeAtFinitePlaceIffInert
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeSelfDualEverywhere
import Definitions.hex_e9.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalDictionaryInertPlace
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.InertLocDict
open GlobalTheory.InertBigCell
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : Pl F} {w : HeightOneSpectrum (𝓞 E)}

theorem GlobalTheory.InertLocDict.one_map_iotaW (hw : Formalism.UG.IsInertAt F E v w) (n : ℕ) :
    (1 : Matrix (Fin n) (Fin n) (w.adicCompletion E)).map (iotaW hw) =
      iotaW hw 1 • (1 : Matrix (Fin n) (Fin n) (AE F E)) := by sorry
