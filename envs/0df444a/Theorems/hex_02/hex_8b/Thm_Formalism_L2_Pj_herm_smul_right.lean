-- Prove2me | Theorems.hex_02.hex_8b.Thm_Formalism_L2_Pj_herm_smul_right
-- name    : Formalism.L2.Pj.herm_smul_right
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:39:58.401795+00:00
-- url     : https://prove2.me/theorems/028b3a3f-8d62-56f4-8136-96b76bc6414c
-- title:
--   Pj: herm smul right
-- statement:
--   The Pj construction uses the herm smul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/UnifGam.lean#L39-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/UnifGam.lean#L39-L42

import Definitions.hex_84.hex_5c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PerFrLact
import Definitions.hex_27.hex_b4.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnifGam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem Formalism.L2.Pj.herm_smul_right (G : Matrix (Fin r) (Fin r) E) (c : 𝓞 E) (u w : Fin r → E) :
    herm G u (c • w) = cc (c : E) * herm G u w := by sorry
