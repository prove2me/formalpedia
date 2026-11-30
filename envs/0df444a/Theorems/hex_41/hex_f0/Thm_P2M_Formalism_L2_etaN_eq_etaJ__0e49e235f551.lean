-- Prove2me | Theorems.hex_41.hex_f0.Thm_P2M_Formalism_L2_etaN_eq_etaJ__0e49e235f551
-- name    : P2M_Formalism_L2_etaN_eq_etaJ__0e49e235f551
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:20:19.601807+00:00
-- url     : https://prove2.me/theorems/41f0d3f6-a86d-5498-ae07-7b2ea5e85b63
-- title:
--   P2 M Formalism L2 eta N eq eta J  0e49e235f551: P2 M Formalism L2 eta N eq eta J  0e49e235f551
-- statement:
--   The P2 M Formalism L2 eta N eq eta J  0e49e235f551 construction uses the P2 M Formalism L2 eta N eq eta J  0e49e235f551 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/EtaClosed.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/EtaClosed.lean#L20-L23

import Definitions.hex_6d.hex_ed.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_HostConj
import Definitions.hex_91.hex_1e.Def_ReciprocityTheory_ReductiveGroups_LocalHeights_Imports
import Definitions.hex_75.hex_26.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_EtaClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField
open Formalism Formalism.L2

theorem P2M_Formalism_L2_etaN_eq_etaJ__0e49e235f551 {D : D7} {M : MtFam D} (T : NormalizedLocalCompatibility D M) (HT : HeckeTied D M) {j : ℕ}
    {w : D.what₂.places.Pl} (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (hw : D.what₂.muAt w ≠ D.what₂.mu0) :
    etaN T j w = D.what₂.etaJ j w := by sorry

alias «Formalism».«L2».«etaN_eq_etaJ'» := P2M_Formalism_L2_etaN_eq_etaJ__0e49e235f551
