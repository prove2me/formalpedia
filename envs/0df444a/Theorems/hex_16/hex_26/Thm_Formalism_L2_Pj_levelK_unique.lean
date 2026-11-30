-- Prove2me | Theorems.hex_16.hex_26.Thm_Formalism_L2_Pj_levelK_unique
-- name    : Formalism.L2.Pj.levelK_unique
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:17:56.417134+00:00
-- url     : https://prove2.me/theorems/16264e31-15a9-5dfc-a17d-ea873dd23dd6
-- title:
--   Pj: level K unique
-- statement:
--   The Pj construction uses the level K unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/InvProofs.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/InvProofs.lean#L14-L16

import Definitions.hex_a6.hex_7b.Def_Formalism_LocalToGlobal_ProjectiveLattices_MapRingEquivTransApply
import Definitions.hex_2f.hex_ab.Def_Formalism_LocalToGlobal_ProjectiveLattices_InvProofs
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
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions MeasureTheory
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.L2.Pj.levelK_unique {V : HSp D} {N : ℕ} {Kf Kf' : Subgroup (GA D V)} (h : IsLevelK V N Kf)
    (h' : IsLevelK V N Kf') : Kf = Kf' := by sorry
