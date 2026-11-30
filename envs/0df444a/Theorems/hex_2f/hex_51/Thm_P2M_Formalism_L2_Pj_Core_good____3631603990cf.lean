-- Prove2me | Theorems.hex_2f.hex_51.Thm_P2M_Formalism_L2_Pj_Core_good____3631603990cf
-- name    : P2M_Formalism_L2_Pj_Core_good____3631603990cf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:00:25.315058+00:00
-- url     : https://prove2.me/theorems/2f517854-c789-5670-8e67-532a5657ae35
-- title:
--   P2 M Formalism L2 Pj Core good    3631603990cf: P2 M Formalism L2 Pj Core good    3631603990cf
-- statement:
--   The P2 M Formalism L2 Pj Core good    3631603990cf construction uses the P2 M Formalism L2 Pj Core good    3631603990cf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/CuspidalL2Subspace.lean#L43-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/CuspidalL2Subspace.lean#L43-L43

import Definitions.hex_c1.hex_95.Def_Formalism_LocalToGlobal_ProjectiveLattices_NonnegIffOfLiesTotal
import Definitions.hex_19.hex_52.Def_Formalism_LocalToGlobal_ProjectiveLattices_L2DefiniteCuspForms
import Definitions.hex_14.hex_fb.Def_Formalism_LocalToGlobal_ProjectiveLattices_RdOrbIntOfLatZ
import Definitions.hex_76.hex_40.Def_Formalism_LocalToGlobal_ProjectiveLattices_SpanRatSmulMem
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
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
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Formalism.L2.Pj.Core
variable (T : Core D)

theorem P2M_Formalism_L2_Pj_Core_good____3631603990cf : GoodEmb T.Q.c T.σ₀ := by sorry

alias «Formalism».«L2».«Pj».«Core».«good_σ₀» := P2M_Formalism_L2_Pj_Core_good____3631603990cf
