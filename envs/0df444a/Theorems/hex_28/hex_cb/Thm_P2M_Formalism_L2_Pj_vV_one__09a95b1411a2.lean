-- Prove2me | Theorems.hex_28.hex_cb.Thm_P2M_Formalism_L2_Pj_vV_one__09a95b1411a2
-- name    : P2M_Formalism_L2_Pj_vV_one__09a95b1411a2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:34:15.296059+00:00
-- url     : https://prove2.me/theorems/28cbec81-c65b-52b0-b5cf-5c3606375ebb
-- title:
--   P2 M Formalism L2 Pj v V one  09a95b1411a2: P2 M Formalism L2 Pj v V one  09a95b1411a2
-- statement:
--   The P2 M Formalism L2 Pj v V one  09a95b1411a2 construction uses the P2 M Formalism L2 Pj v V one  09a95b1411a2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/NormalizedValuationMul.lean#L68-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/NormalizedValuationMul.lean#L68-L68

import Definitions.hex_6f.hex_d1.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PublishedIntClosHolds
import Definitions.hex_7d.hex_3f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExtendedPointBaseChange
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_9b.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormalizedValuationMul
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
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {E : PtExt X} {hM : IntAtExt X E}
  {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData (xplus X E hM) ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)}
variable {T : CDVR}

theorem P2M_Formalism_L2_Pj_vV_one__09a95b1411a2 : vV T.V (1 : T.Fr) = 0 := by sorry

alias «Formalism».«L2».«Pj».«vV_one'» := P2M_Formalism_L2_Pj_vV_one__09a95b1411a2
