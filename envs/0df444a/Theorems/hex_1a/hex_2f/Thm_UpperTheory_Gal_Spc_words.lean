-- Prove2me | Theorems.hex_1a.hex_2f.Thm_UpperTheory_Gal_Spc_words
-- name    : UpperTheory.Gal.Spc.words
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:28:28.590923+00:00
-- url     : https://prove2.me/theorems/1a2f716a-83c2-52bf-b72e-3bd66063cd56
-- title:
--   Spc: words
-- statement:
--   The Spc construction uses the words property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ScalarCommutation/PolySupp.lean#L114-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ScalarCommutation/PolySupp.lean#L114-L121

import Mathlib
import Definitions.hex_9a.hex_11.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_TypeSlice
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_ed.hex_be.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicIndexEquality_CommensuratedOfIsOpenIsCompact
import Definitions.hex_09.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_PolySupp
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Formalism.UG (Hecke conv IsCommensurated)
open UpperTheory.Gal.LocalSmoothExtension (wordFn polyFn)
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Spc

theorem UpperTheory.Gal.Spc.words : Words := by sorry
