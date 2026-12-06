-- Prove2me | Theorems.hex_3b.hex_5d.Thm_GlobalTheory_FontaineAdm_fontaineProperties_all_places
-- name    : GlobalTheory.FontaineAdm.fontaineProperties_all_places
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:59:21.850436+00:00
-- url     : https://prove2.me/theorems/3b5d92de-6467-5fc1-9186-1133c04ecbc8
-- title:
--   Fontaine Adm: fontaine Properties all places
-- statement:
--   The Fontaine Adm construction uses the fontaine Properties all places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FontainePropertiesAllPlacesAlt.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FontainePropertiesAllPlacesAlt.lean#L11-L12

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_96.hex_20.Def_Formalism_SharpRestriction_SmoothDesignExistence_ContinuousHom
import Definitions.hex_63.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineAtAll
import Definitions.hex_09.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontainePropertiesAllPlacesAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.FontaineAdm

theorem GlobalTheory.FontaineAdm.fontaineProperties_all_places : ∀ (D : D7) (i : D.nd.Loc), Formalism.MainNotions.TruncatedSeriesCountingIdentities.FontaineAtPlacesOverL (D := D) i := by sorry
