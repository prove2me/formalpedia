-- Prove2me | Theorems.hex_17.hex_d1.Thm_P2M_Formalism_L2_Pj_hdL___d6251e0baf55
-- name    : P2M_Formalism_L2_Pj_hdL___d6251e0baf55
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:57:33.660296+00:00
-- url     : https://prove2.me/theorems/17d16744-49f0-5b7b-83e2-cb5216322dd7
-- title:
--   P2 M Formalism L2 Pj hd L   d6251e0baf55: P2 M Formalism L2 Pj hd L   d6251e0baf55
-- statement:
--   The P2 M Formalism L2 Pj hd L   d6251e0baf55 construction uses the P2 M Formalism L2 Pj hd L   d6251e0baf55 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LiftLoc.lean#L51-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LiftLoc.lean#L51-L55

import Definitions.hex_98.hex_68.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftCurveSt
import Definitions.hex_86.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_SecPtRed
import Definitions.hex_b3.hex_97.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLoc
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
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain Finset
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {E : PtExt X} {hM : IntAtExt X E}
  {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData (xplus X E hM) ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)}
  {y : PtsG G la → E.Pt' la}
variable (hs : ∀ ζ, SecPt ζ (y ζ))

theorem P2M_Formalism_L2_Pj_hdL___d6251e0baf55 (β : Idx D j G.N →₀ ℕ) (x : Lc (xplus X E hM) la G.w) :
    hdL hs β (ιL hs x) = ιL hs (hasse (xplus X E hM) la G.w β x) := by sorry

alias «Formalism».«L2».«Pj».«hdL_ι» := P2M_Formalism_L2_Pj_hdL___d6251e0baf55
