-- Prove2me | Theorems.hex_23.hex_20.Thm_Formalism_L2_Pj_xplus_Pt
-- name    : Formalism.L2.Pj.xplus_Pt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:44:12.25468+00:00
-- url     : https://prove2.me/theorems/2320037f-e460-42cf-b160-c395b374cb6a
-- title:
--   Pj: xplus Pt
-- statement:
--   The Pj construction uses the xplus Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ExtendedPointBaseChange.lean#L69-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ExtendedPointBaseChange.lean#L69-L69

import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_7d.hex_3f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExtendedPointBaseChange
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra NumberField IsDedekindDomain
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable (X : PJ D B P j) (E : PtExt X) (hM : IntAtExt X E)

theorem Formalism.L2.Pj.xplus_Pt (la : HeightOneSpectrum (𝓞 B.KO)) : (xplus X E hM).Pt la = (X.Pt la ⊕ E.Pt' la) := by sorry
