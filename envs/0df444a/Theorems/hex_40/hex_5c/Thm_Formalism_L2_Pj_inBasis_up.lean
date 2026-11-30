-- Prove2me | Theorems.hex_40.hex_5c.Thm_Formalism_L2_Pj_inBasis_up
-- name    : Formalism.L2.Pj.inBasis_up
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:36:22.701989+00:00
-- url     : https://prove2.me/theorems/405ce2d6-d90e-5235-a381-888901a20058
-- title:
--   Pj: in Basis up
-- statement:
--   The Pj construction uses the in Basis up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/XPlusWireT.lean#L35-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/XPlusWireT.lean#L35-L35

import Definitions.hex_58.hex_cb.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntegralExtensionOfRegR1
import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_fd.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_XPlusWireT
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D}
variable {j : ℕ} (X : PJ D B P j) (E : PtExt X) (hM : IntAtExt X E) {ka wL wF : WeightFamilies.Wt D j}
variable {X} (G : GlobalFamilyData X ka wL wF)

theorem Formalism.L2.Pj.inBasis_up (la : HeightOneSpectrum (𝓞 B.KO)) : InBasis (gd2Xplus G E hM) la ↔ InBasis G la := by sorry
