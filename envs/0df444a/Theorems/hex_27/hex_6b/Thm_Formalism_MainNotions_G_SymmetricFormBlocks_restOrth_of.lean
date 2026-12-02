-- Prove2me | Theorems.hex_27.hex_6b.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_restOrth_of
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.restOrth_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T12:14:24.496664+00:00
-- url     : https://prove2.me/theorems/276bc58e-9c15-5a2e-9ed1-fee1e5b12c57
-- title:
--   Symmetric Form Blocks: rest Orth of
-- statement:
--   The Symmetric Form Blocks construction uses the rest Orth of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/BePhiAddLeft.lean#L47-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/BePhiAddLeft.lean#L47-L54

import Definitions.hex_d6.hex_9c.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BejjSmulLeft
import Definitions.hex_86.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BePhiAddLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.GM.ProjS
variable (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst)
variable {C0 CE1 CE2 X}

theorem Formalism.MainNotions.G.SymmetricFormBlocks.restOrth_of (CM : ℝ) (hp2 : X.p ≠ 2) (hO : OrthLat) (hS : RestSymm C0 CE1 CE2 X)
    (hF : RestLjjFin C0 CE1 CE2 X) : RestOrth C0 CE1 CE2 X CM := by sorry
