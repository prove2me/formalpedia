-- Prove2me | Theorems.hex_44.hex_f8.Thm_Formalism_MainNotions_Gaps_T0_nu_le_of_tieW
-- name    : Formalism.MainNotions.Gaps.T0.nu_le_of_tieW
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:00:49.419214+00:00
-- url     : https://prove2.me/theorems/44f88598-40f4-53be-863b-532751756519
-- title:
--   T0: nu le of tie W
-- statement:
--   The T0 construction uses the nu le of tie W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LocalFormOfWeakForm.lean#L218-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LocalFormOfWeakForm.lean#L218-L229

import Definitions.hex_a7.hex_92.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ConclOfHyp
import Definitions.hex_6c.hex_b0.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LocalFormOfWeakForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.T0
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}

theorem Formalism.MainNotions.Gaps.T0.nu_le_of_tieW (large₂ : SizeData₂ D) (X : PJ D B P j) (H : KHyp) (S : Scal B) (ka wL : WeightFamilies.Wt D j)
    (nus : HeightOneSpectrum (𝓞 B.KO) → ℝ) (la : HeightOneSpectrum (𝓞 B.KO))
    (hH1 : H1 large₂ X H S wL nus) (L : LocDat X ka la) (hTie : L.InTieW S wL) (z : L.ι) :
    L.ν z ≤ nus la + max 0 (cc D large₂ H.Cc H.Ac H.CRc wL) * L.v z := by sorry
