-- Prove2me | Theorems.hex_1c.hex_57.Thm_LateralTheory_E_SecPrePf_SecPre_of
-- name    : LateralTheory.E.SecPrePf.SecPre_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T09:42:49.516143+00:00
-- url     : https://prove2.me/theorems/1c57bb6d-d3e4-5305-b2a2-12ebf748a0e9
-- title:
--   Sec Pre Pf: Sec Pre of
-- statement:
--   The Sec Pre Pf construction uses the Sec Pre of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SecPrePf.lean#L113-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SecPrePf.lean#L113-L115

import Definitions.hex_16.hex_3c.Def_Development_EtaleCohomology_EtaleSheaves_SHEqvPf
import Definitions.hex_41.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_SecPrePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC Opposite
open LateralTheory LateralTheory.E LateralTheory.E.SecPrePf
open LateralTheory.E.t_E3Cut
variable {R : Type} [CommRing R]

theorem LateralTheory.E.SecPrePf.SecPre_of (hSec : SHSection) : LateralTheory.E.SHEqvPf.SecPre := by sorry
