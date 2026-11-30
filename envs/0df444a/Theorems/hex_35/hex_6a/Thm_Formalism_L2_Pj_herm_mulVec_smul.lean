-- Prove2me | Theorems.hex_35.hex_6a.Thm_Formalism_L2_Pj_herm_mulVec_smul
-- name    : Formalism.L2.Pj.herm_mulVec_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:40:05.432502+00:00
-- url     : https://prove2.me/theorems/356a952e-9178-5489-af96-c6fc183794d5
-- title:
--   Pj: herm mul Vec smul
-- statement:
--   The Pj construction uses the herm mul Vec smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/UnifGam.lean#L44-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/UnifGam.lean#L44-L45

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

theorem Formalism.L2.Pj.herm_mulVec_smul (G : Matrix (Fin r) (Fin r) E) (γ : Matrix (Fin r) (Fin r) E) (c : 𝓞 E) (u : Fin r → E) :
    γ *ᵥ (c • u) = c • (γ *ᵥ u) := by sorry
