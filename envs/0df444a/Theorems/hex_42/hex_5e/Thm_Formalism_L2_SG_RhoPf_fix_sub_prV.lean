-- Prove2me | Theorems.hex_42.hex_5e.Thm_Formalism_L2_SG_RhoPf_fix_sub_prV
-- name    : Formalism.L2.SG.RhoPf.fix_sub_prV
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:40:17.782229+00:00
-- url     : https://prove2.me/theorems/425ed3a1-3635-57e7-8723-70b0c323c5a5
-- title:
--   Rho Pf: fix sub pr V
-- statement:
--   The Rho Pf construction uses the fix sub pr V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/MemLatGmap.lean#L60-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/MemLatGmap.lean#L60-L64

import Mathlib
import Definitions.hex_74.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CardAutLzGmap
import Definitions.hex_d6.hex_f9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MemLatGmap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Matrix NumberField
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RhoPf
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LatDict
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)

theorem Formalism.L2.SG.RhoPf.fix_sub_prV (g : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (hge : ∀ a, g (X.eX a) = X.eX a) (hgf : ∀ a, g (X.fY a) = X.fY a) (v : (VS D).V) :
    g (v - prV X v) = v - prV X v := by sorry
