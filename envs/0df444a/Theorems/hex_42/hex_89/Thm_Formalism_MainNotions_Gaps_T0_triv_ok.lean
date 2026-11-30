-- Prove2me | Theorems.hex_42.hex_89.Thm_Formalism_MainNotions_Gaps_T0_triv_ok
-- name    : Formalism.MainNotions.Gaps.T0.triv_ok
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:00:58.835132+00:00
-- url     : https://prove2.me/theorems/4289252f-856a-5085-bc52-8348ac7915af
-- title:
--   T0: triv ok
-- statement:
--   The T0 construction uses the triv ok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LocalFormOfWeakForm.lean#L91-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LocalFormOfWeakForm.lean#L91-L129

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

theorem Formalism.MainNotions.Gaps.T0.triv_ok (X : PJ D B P j) (S : Scal B) (ka wL wF : WeightFamilies.Wt D j) (T e : ℕ)
    (la : HeightOneSpectrum (𝓞 B.KO)) (ϖ : X.Ol la) (hϖ : Irreducible ϖ)
    (hL : InLat X ka la S wL wF T) (hle : ThW X S ka wL wF T la ≤ MW X ka la) :
    (trivDat X S ka wL wF T la ϖ).Ok S wL wF T e := by sorry
