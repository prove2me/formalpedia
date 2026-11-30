-- Prove2me | Theorems.hex_44.hex_75.Thm_Formalism_MainNotions_DIV_Inh_exists_provision_empty_pieces
-- name    : Formalism.MainNotions.DIV.Inh.exists_provision_empty_pieces
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:50:19.459906+00:00
-- url     : https://prove2.me/theorems/44759d55-9e95-5f11-8a69-4706dea39bae
-- title:
--   Inh: exists provision empty pieces
-- statement:
--   The Inh construction uses the exists provision empty pieces property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/WeightAlgebra.lean#L103-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/WeightAlgebra.lean#L103-L118

import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_66.hex_1c.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightFamilies
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions

theorem Formalism.MainNotions.DIV.Inh.exists_provision_empty_pieces (D : D7) (h : OsRingOfIntegers D) :
    ∃ B : WeightFamilies.Prov D, ∀ (P : ModuliIntegralCharts.Prov D) (j : ℕ), IsEmpty (WeightAlgebra.PJ D B P j) := by sorry
