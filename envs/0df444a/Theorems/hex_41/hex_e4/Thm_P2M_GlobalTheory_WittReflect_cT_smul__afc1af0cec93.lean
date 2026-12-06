-- Prove2me | Theorems.hex_41.hex_e4.Thm_P2M_GlobalTheory_WittReflect_cT_smul__afc1af0cec93
-- name    : P2M_GlobalTheory_WittReflect_cT_smul__afc1af0cec93
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:06:47.64751+00:00
-- url     : https://prove2.me/theorems/41e43f51-dcd1-5328-b953-d460a6886f33
-- title:
--   P2 M Global Theory Witt Reflect c T smul  afc1af0cec93: P2 M Global Theory Witt Reflect c T smul  afc1af0cec93
-- statement:
--   The P2 M Global Theory Witt Reflect c T smul  afc1af0cec93 construction uses the P2 M Global Theory Witt Reflect c T smul  afc1af0cec93 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryMovesIsotropicLineToScalar.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryMovesIsotropicLineToScalar.lean#L27-L29

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPurelyImaginaryElement
import Definitions.hex_b3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermNDSmulSkewForm
import Definitions.hex_24.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryMovesIsotropicLineToScalar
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open GlobalTheory GlobalTheory.WittReflect
open Matrix
variable {E : Type} [Field E]

theorem P2M_GlobalTheory_WittReflect_cT_smul__afc1af0cec93 (s : E →+* E) (c : E) {m p : Type} (M : Matrix m p E) :
    Formalism.UG.cT s (c • M) = s c • Formalism.UG.cT s M := by sorry

alias «GlobalTheory».«WittReflect».«cT_smul'» := P2M_GlobalTheory_WittReflect_cT_smul__afc1af0cec93
