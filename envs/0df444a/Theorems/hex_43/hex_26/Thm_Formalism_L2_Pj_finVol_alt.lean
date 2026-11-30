-- Prove2me | Theorems.hex_43.hex_26.Thm_Formalism_L2_Pj_finVol_alt
-- name    : Formalism.L2.Pj.finVol_alt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:50:05.17906+00:00
-- url     : https://prove2.me/theorems/4326b51d-2e6f-56f9-8fff-e8373f21585f
-- title:
--   Pj: fin Vol alt
-- statement:
--   The Pj construction uses the fin Vol alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/VolProofs.lean#L54-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/VolProofs.lean#L54-L54

import Definitions.hex_93.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_EquivariantFiniteGroup
import Definitions.hex_aa.hex_64.Def_Formalism_LocalToGlobal_ProjectiveLattices_VolProofs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH MeasureTheory Formalism.L2.Theta
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.L2 Formalism.L2.Pj
variable {D : D7}

theorem Formalism.L2.Pj.finVol_alt (h : VolTieG D) (j : ℕ) : FinVol (D.sp.W j) := by sorry
