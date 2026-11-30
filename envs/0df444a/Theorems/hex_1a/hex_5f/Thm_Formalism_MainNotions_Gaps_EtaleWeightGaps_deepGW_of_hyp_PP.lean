-- Prove2me | Theorems.hex_1a.hex_5f.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_deepGW_of_hyp_PP
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.deepGW_of_hyp_PP
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:58:19.791653+00:00
-- url     : https://prove2.me/theorems/1a5f0ef8-9b56-5cb4-a68c-2057f33c81c3
-- title:
--   Etale Weight Gaps: deep GW of hyp PP
-- statement:
--   The Etale Weight Gaps construction uses the deep GW of hyp PP property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/VanishingOrderLeWeightSize.lean#L222-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/VanishingOrderLeWeightSize.lean#L222-L233

import Definitions.hex_2e.hex_75.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_GlobalFamilyData
import Definitions.hex_a2.hex_4d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_VanishingOrderLeWeightSize
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.SizeBoundsAlt
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.deepGW_of_hyp_PP (large₂ : SizeData₂ D) (X : Prov D B P) (K : KAdm) (H : KHyp) (Ch Ah Cq Aq C2 A2 CR Bx CT : ℝ)
    (hA : AdmW large₂ X K H Ch Ah Cq Aq) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (S : Scal B) {ka wL wF : WeightFamilies.Wt D j}
    (T nP nW : ℕ) (h0 : ℝ) (nus : HeightOneSpectrum (𝓞 B.KO) → ℝ)
    (hH : Hyp large₂ (X j h1 h2) H C2 A2 CR Bx CT S ka wL wF T nP nW h0 nus)
    (G : GlobalFamilyData (X j h1 h2) ka wL wF) (c Gc PH Prw Pet Pd : ℝ)
    (hT : G.Tied large₂ S K.CRm T c Gc Prw Ch Ah K.Cf K.Af) (hI : DeepIn (X j h1 h2) ka large₂ K.CG K.AG Pd)
    (hP : PolyDom (j := j) D B large₂ K H C2 A2 CR Ch Ah Cq Aq Gc PH Prw Pet Pd ka) :
    ∑' la, (SizeBoundsAlt.gaussC (B.Mlat j ka) G.zc la : ℝ) * (X j h1 h2).lN la ≤ G.rz * (WeightFamilies.PPv D large₂ C2 A2 * ka.size) := by sorry
