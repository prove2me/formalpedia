-- Prove2me | Theorems.hex_28.hex_ee.Thm_Formalism_L2_mem_goodPts_iff
-- name    : Formalism.L2.mem_goodPts_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:45:38.184699+00:00
-- url     : https://prove2.me/theorems/28ee8cae-9343-5e3e-93e9-ef5e0f3c9871
-- title:
--   L2: mem good Pts iff
-- statement:
--   The L2 construction uses the mem good Pts iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverEta.lean#L436-L448
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverEta.lean#L436-L448

import Definitions.hex_36.hex_6c.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverThm
import Definitions.hex_f4.hex_0d.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverLen
import Definitions.hex_20.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverEta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Module Module.End
open Formalism Formalism.L2
variable {D : D7} {M : MtFam D}

theorem Formalism.L2.mem_goodPts_iff (T : NormalizedLocalCompatibility D M) {j : ℕ} {w : D.what₂.places.Pl} {i : D.nd.Loc}
    (h : i ∈ D.nd.locs j w) (x : D.nd.X i) :
    x ∈ D.nd.Zgood i ↔ (T.ptX j w i h x).1 ∈ goodPts T j w := by sorry
