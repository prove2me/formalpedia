-- Prove2me | Theorems.hex_0f.hex_65.Thm_Formalism_L2_Pj_extended_points_left
-- name    : Formalism.L2.Pj.extended_points_left
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:46:26.756413+00:00
-- url     : https://prove2.me/theorems/0f6556a5-66c9-58ce-83e2-7cbe08667bc9
-- title:
--   Pj: extended points left
-- statement:
--   The Pj construction uses the extended points left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ExtendedPointBaseChange.lean#L77-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ExtendedPointBaseChange.lean#L77-L78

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

theorem Formalism.L2.Pj.extended_points_left (la : HeightOneSpectrum (𝓞 B.KO)) (y : X.Pt la) :
    (xplus X E hM).pt66 la (.inl y) = X.pt66 la y := by sorry
