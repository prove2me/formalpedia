-- Prove2me | Theorems.hex_19.hex_5f.Thm_LateralTheory_E_SysFMPfAlg_isClosedImmersion_basicOpen_idem
-- name    : LateralTheory.E.SysFMPfAlg.isClosedImmersion_basicOpen_idem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:09:47.698346+00:00
-- url     : https://prove2.me/theorems/195f8743-31ee-5619-87db-df80d7864d14
-- title:
--   Sys FMPf Alg: is Closed Immersion basic Open idem
-- statement:
--   The Sys FMPf Alg construction uses the is Closed Immersion basic Open idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SysFMPfAlg.lean#L79-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SysFMPfAlg.lean#L79-L81

import Definitions.hex_9d.hex_7c.Def_Development_EtaleCohomology_EtaleSheaves_SysFMPf
import Definitions.hex_0e.hex_f1.Def_Development_EtaleCohomology_EtaleSheaves_SysFMPfAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.SysFMPfAlg
open LateralTheory.E.BuildCut
open AlgebraicGeometry

theorem LateralTheory.E.SysFMPfAlg.isClosedImmersion_basicOpen_idem {X : Scheme.{0}} {s : Γ(X, ⊤)} (hs : IsIdempotentElem s) :
    IsClosedImmersion (X.basicOpen s).ι := by sorry
