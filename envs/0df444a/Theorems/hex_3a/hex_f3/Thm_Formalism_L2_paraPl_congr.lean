-- Prove2me | Theorems.hex_3a.hex_f3.Thm_Formalism_L2_paraPl_congr
-- name    : Formalism.L2.paraPl_congr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:36:54.034399+00:00
-- url     : https://prove2.me/theorems/3af3f7ab-4941-4907-8379-c0d684fe00e9
-- title:
--   L2: para Pl congr
-- statement:
--   The L2 construction uses the para Pl congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GaloisLevelStructure/TiedLevel.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GaloisLevelStructure/TiedLevel.lean#L37-L39

import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_18.hex_a5.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsLevel
import Definitions.hex_9d.hex_57.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain
open Formalism Formalism.L2

theorem Formalism.L2.paraPl_congr (D : D7) (tup : D.what₂.Tup → Fin D.R.m → Host.HChar D.host.E) (i i' : D.nd.Loc) (j : Fin D.R.m)
    (e : D.nd.mu i = D.nd.mu i') : paraPl D tup i j = paraPl D tup i' j := by sorry
