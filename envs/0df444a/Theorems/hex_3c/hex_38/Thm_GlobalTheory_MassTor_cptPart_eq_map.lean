-- Prove2me | Theorems.hex_3c.hex_38.Thm_GlobalTheory_MassTor_cptPart_eq_map
-- name    : GlobalTheory.MassTor.cptPart_eq_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:40:51.790647+00:00
-- url     : https://prove2.me/theorems/3c3860ad-25ed-58a3-8622-5f0338d05598
-- title:
--   Mass Tor: cpt Part eq map
-- statement:
--   The Mass Tor construction uses the cpt Part eq map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedCentralizerMassEqOfTopEquiv.lean#L21-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedCentralizerMassEqOfTopEquiv.lean#L21-L31

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_ee.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerMassEqOfTopEquiv
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.MassTor
variable {G : Type} [Group G] [TopologicalSpace G]

theorem GlobalTheory.MassTor.cptPart_eq_map {T : Subgroup G} (hT : IsClosed (T : Set G)) :
    cptPart T = (Subgroup.closure {t : T | IsCompact (closure (Subgroup.zpowers t : Set T))}).map T.subtype := by sorry
