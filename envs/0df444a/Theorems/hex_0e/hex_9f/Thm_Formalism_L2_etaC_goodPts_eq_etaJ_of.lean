-- Prove2me | Theorems.hex_0e.hex_9f.Thm_Formalism_L2_etaC_goodPts_eq_etaJ_of
-- name    : Formalism.L2.etaC_goodPts_eq_etaJ_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:52:49.802625+00:00
-- url     : https://prove2.me/theorems/0e9f4c28-0b5c-554a-9658-736130c5d39e
-- title:
--   L2: eta C good Pts eq eta J of
-- statement:
--   The L2 construction uses the eta C good Pts eq eta J of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverAct.lean#L101-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverAct.lean#L101-L104

import Definitions.hex_20.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverEta
import Definitions.hex_c2.hex_30.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain Module Module.End
open Formalism Formalism.L2
variable {D : D7} {M : MtFam D}

theorem Formalism.L2.etaC_goodPts_eq_etaJ_of (T : NormalizedLocalCompatibility D M) (hstd : HeckeStdTw T.B) (HT : HeckeTied D M) (hex : SplitEx D)
    {j : ℕ} {w : D.what₂.places.Pl} (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (hw : D.what₂.muAt w ≠ D.what₂.mu0) :
    etaC T.B j w (goodPts T j w) = D.what₂.etaJ j w := by sorry
