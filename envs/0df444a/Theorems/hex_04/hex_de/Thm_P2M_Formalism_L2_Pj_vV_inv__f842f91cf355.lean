-- Prove2me | Theorems.hex_04.hex_de.Thm_P2M_Formalism_L2_Pj_vV_inv__f842f91cf355
-- name    : P2M_Formalism_L2_Pj_vV_inv__f842f91cf355
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:34:14.957987+00:00
-- url     : https://prove2.me/theorems/04defb62-d500-5456-b034-5d5143f259bb
-- title:
--   P2 M Formalism L2 Pj v V inv  f842f91cf355: P2 M Formalism L2 Pj v V inv  f842f91cf355
-- statement:
--   The P2 M Formalism L2 Pj v V inv  f842f91cf355 construction uses the P2 M Formalism L2 Pj v V inv  f842f91cf355 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/NormalizedValuationMul.lean#L70-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/NormalizedValuationMul.lean#L70-L73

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

theorem P2M_Formalism_L2_Pj_vV_inv__f842f91cf355 {b : T.Fr} (hb : b ≠ 0) : vV T.V b⁻¹ = - vV T.V b := by sorry

alias «Formalism».«L2».«Pj».«vV_inv'» := P2M_Formalism_L2_Pj_vV_inv__f842f91cf355
