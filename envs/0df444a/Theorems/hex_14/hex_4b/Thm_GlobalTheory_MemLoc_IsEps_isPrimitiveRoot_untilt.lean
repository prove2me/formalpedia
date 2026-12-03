-- Prove2me | Theorems.hex_14.hex_4b.Thm_GlobalTheory_MemLoc_IsEps_isPrimitiveRoot_untilt
-- name    : GlobalTheory.MemLoc.IsEps.isPrimitiveRoot_untilt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T06:32:02.908726+00:00
-- url     : https://prove2.me/theorems/144bdc80-4dd4-5bb5-85cf-162ba26e7319
-- title:
--   Is Eps: is Primitive Root untilt
-- statement:
--   The Is Eps construction uses the is Primitive Root untilt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FontaineThetaEqZeroIffFontaineXiElementDvd.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FontaineThetaEqZeroIffFontaineXiElementDvd.lean#L11-L17

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_e4.hex_1f.Def_ReciprocityTheory_DualLattices_Imports
import Definitions.hex_58.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineThetaEqZeroIffFontaineXiElementDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc

theorem GlobalTheory.MemLoc.IsEps.isPrimitiveRoot_untilt {l : ℕ} [hl : Fact l.Prime] {e : Per.Fl l} (h : IsEps e) :
    IsPrimitiveRoot ((frobeniusEquiv (Per.Fl l) l).symm e).untilt l := by sorry
