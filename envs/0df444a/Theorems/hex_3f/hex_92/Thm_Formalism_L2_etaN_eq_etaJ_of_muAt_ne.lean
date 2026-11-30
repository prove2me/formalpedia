-- Prove2me | Theorems.hex_3f.hex_92.Thm_Formalism_L2_etaN_eq_etaJ_of_muAt_ne
-- name    : Formalism.L2.etaN_eq_etaJ_of_muAt_ne
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:45:28.945028+00:00
-- url     : https://prove2.me/theorems/3f925bd0-e50b-5275-8fa0-99bab9bfc326
-- title:
--   L2: eta N eq eta J of mu At ne
-- statement:
--   The L2 construction uses the eta N eq eta J of mu At ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/HostConj.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/HostConj.lean#L36-L40

import Definitions.hex_d6.hex_6b.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverMain
import Definitions.hex_6d.hex_ed.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_HostConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField
open Formalism Formalism.L2

theorem Formalism.L2.etaN_eq_etaJ_of_muAt_ne {D : D7} {M : MtFam D} (T : NormalizedLocalCompatibility D M)
    (h : ReciprocityTheory.ChartRestriction.L3H.HeckeStdStatement) (HT : HeckeTied D M) {j : ℕ}
    {w : D.what₂.places.Pl} (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (hw : D.what₂.muAt w ≠ D.what₂.mu0) :
    etaN T j w = D.what₂.etaJ j w := by sorry
