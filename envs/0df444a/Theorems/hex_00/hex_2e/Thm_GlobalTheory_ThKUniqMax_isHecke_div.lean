-- Prove2me | Theorems.hex_00.hex_2e.Thm_GlobalTheory_ThKUniqMax_isHecke_div
-- name    : GlobalTheory.ThKUniqMax.isHecke_div
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:16:59.920499+00:00
-- url     : https://prove2.me/theorems/002edbce-dffe-552c-9d93-ad011cd38ce6
-- title:
--   Th KUniq Max: is Hecke div
-- statement:
--   The Th KUniq Max construction uses the is Hecke div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalPolynomialSubmoduleMatching.lean#L42-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalPolynomialSubmoduleMatching.lean#L42-L45

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_82.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationCmExtensionStatement
import Definitions.hex_5b.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPolynomialSubmoduleMatching
import Theorems.hex_0f.hex_78.Thm_GlobalTheory_ThK_Check_isHecke_div

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.ThKUniqMax
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThKUniqMax.isHecke_div {χ χ' : Chr F E} (h : IsHecke F E χ) (h' : IsHecke F E χ') : IsHecke F E (χ / χ') := by sorry
