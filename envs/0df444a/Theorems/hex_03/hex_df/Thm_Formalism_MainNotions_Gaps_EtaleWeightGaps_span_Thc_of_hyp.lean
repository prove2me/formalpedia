-- Prove2me | Theorems.hex_03.hex_df.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_span_Thc_of_hyp
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.span_Thc_of_hyp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:00:11.49508+00:00
-- url     : https://prove2.me/theorems/03df5816-debf-556e-bd25-8d6a8ce58e2f
-- title:
--   Etale Weight Gaps: span Thc of hyp
-- statement:
--   The Etale Weight Gaps construction uses the span Thc of hyp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/IsLatticeOfAdmissible.lean#L62-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/IsLatticeOfAdmissible.lean#L62-L69

import Definitions.hex_e3.hex_d3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LenAtEqZeroOfSubsingleton
import Definitions.hex_3a.hex_63.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IsLatticeOfAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.T0
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.span_Thc_of_hyp {large₂ : SizeData₂ D} {X : PJ D B P j} {H : KHyp} {C2 A2 CR Bx CT : ℝ} {S : Scal B}
    {ka wL wF : WeightFamilies.Wt D j} {T nP nW : ℕ} {h0 : ℝ} {nus : HeightOneSpectrum (𝓞 B.KO) → ℝ}
    (hH : Hyp large₂ X H C2 A2 CR Bx CT S ka wL wF T nP nW h0 nus) :
    Submodule.span B.KO (X.Thc S.sF wF : Set (B.Cusp j wF)) = ⊤ ∧
    Submodule.span B.KO (X.Thc S.s0 (X.wF0 wL wF) : Set (B.Cusp j (X.wF0 wL wF))) = ⊤ ∧
    Submodule.span B.KO (X.Thc S.sK ka : Set (B.Cusp j ka)) = ⊤ := by sorry
