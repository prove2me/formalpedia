-- Prove2me | Theorems.hex_0c.hex_d3.Thm_Formalism_L2_Pj_star_mulVec_fx
-- name    : Formalism.L2.Pj.star_mulVec_fx
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:46:06.745938+00:00
-- url     : https://prove2.me/theorems/0cd3aa33-b295-509f-8604-29c4c6b5d1d6
-- title:
--   Pj: star mul Vec fx
-- statement:
--   The Pj construction uses the star mul Vec fx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/FrameEx.lean#L302-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/FrameEx.lean#L302-L307

import Definitions.hex_41.hex_25.Def_Formalism_LocalToGlobal_ProjectiveLattices_FibreUniformisationLevelTwo
import Definitions.hex_28.hex_5b.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnifGen
import Definitions.hex_49.hex_54.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameEx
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
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem Formalism.L2.Pj.star_mulVec_fx (Γ : Matrix (Fin r) (Fin r) ℂ) (w : Fin r → ℂ) :
    star (Γ *ᵥ w) = (Γ.map (starRingEnd ℂ)) *ᵥ star w := by sorry
