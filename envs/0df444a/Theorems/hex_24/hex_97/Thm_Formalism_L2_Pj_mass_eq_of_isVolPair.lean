-- Prove2me | Theorems.hex_24.hex_97.Thm_Formalism_L2_Pj_mass_eq_of_isVolPair
-- name    : Formalism.L2.Pj.mass_eq_of_isVolPair
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:30:41.053673+00:00
-- url     : https://prove2.me/theorems/2497417f-2ff2-5402-8368-7b20f48681d4
-- title:
--   Pj: mass eq of is Vol Pair
-- statement:
--   The Pj construction uses the mass eq of is Vol Pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/VolProofs.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/VolProofs.lean#L29-L32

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

theorem Formalism.L2.Pj.mass_eq_of_isVolPair (h : VolTieG D) (V : HSp D) (hs : V.SigOK) {μ : Measure (GA D V)}
    {𝓕 : Set (GA D V)} (hp : IsVolPair D V μ 𝓕) : μ 𝓕 = ENNReal.ofReal (D.vol V) := by sorry
