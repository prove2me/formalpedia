-- Prove2me | Theorems.hex_38.hex_1c.Thm_GlobalTheory_Mem_BaseEx_conjugate_emb
-- name    : GlobalTheory.Mem.BaseEx.conjugate_emb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T08:51:12.719492+00:00
-- url     : https://prove2.me/theorems/381ca2c5-947e-55b4-b0e6-8d41198c5257
-- title:
--   Base Ex: conjugate emb
-- statement:
--   The Base Ex construction uses the conjugate emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsTotallyComplexOfI.lean#L47-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsTotallyComplexOfI.lean#L47-L56

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_12.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGaloisSubfieldConjStable
import Definitions.hex_7c.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinsetTypeNormPrincipal
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_4d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsBaseTwoWords
import Definitions.hex_27.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsTotallyComplexOfI
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_0a.hex_40.Thm_GlobalTheory_Mem_BaseField_conjugate_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.BaseEx
variable {R : Ranks} (H : Host R)

theorem GlobalTheory.Mem.BaseEx.conjugate_emb (g : R.GG) :
    ComplexEmbedding.conjugate (H.emb g) = H.emb (g * R.cc) := by sorry
