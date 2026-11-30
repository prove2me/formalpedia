-- Prove2me | Theorems.hex_0b.hex_7d.Thm_LateralTheory_E_E4_LeafFinVal_of
-- name    : LateralTheory.E.E4.LeafFinVal_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:53:08.129052+00:00
-- url     : https://prove2.me/theorems/0b7def80-6f67-5643-bedf-c6cb699041cb
-- title:
--   E4: Leaf Fin Val of
-- statement:
--   The E4 construction uses the Leaf Fin Val of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafFinValPf.lean#L86-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafFinValPf.lean#L86-L148

import Definitions.hex_c8.hex_78.Def_Development_EtaleCohomology_EtaleSheaves_LeafOrdInfLocalPf
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.RingTheory.Norm.Defs
import Definitions.hex_93.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafFinValPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.E4
open Polynomial IsDedekindDomain

theorem LateralTheory.E.E4.LeafFinVal_of : LeafFinVal := by sorry
