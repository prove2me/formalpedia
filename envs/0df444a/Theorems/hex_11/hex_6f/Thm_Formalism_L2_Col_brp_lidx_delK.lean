-- Prove2me | Theorems.hex_11.hex_6f.Thm_Formalism_L2_Col_brp_lidx_delK
-- name    : Formalism.L2.Col.brp_lidx_delK
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T17:51:18.824042+00:00
-- url     : https://prove2.me/theorems/116f7430-d6c3-571b-bf95-9b0776ba4be1
-- title:
--   Col: brp lidx del K
-- statement:
--   The Col construction uses the brp lidx del K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrpColLatOneSpan.lean#L97-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrpColLatOneSpan.lean#L97-L105

import Mathlib
import Definitions.hex_45.hex_92.Def_Formalism_LocalToGlobal_Columns_BrpAevalScaleMonomial
import Definitions.hex_45.hex_e0.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ImageLcv
import Definitions.hex_94.hex_8d.Def_Formalism_LocalToGlobal_Columns_BrpColLatOneSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HN Formalism.HermitianLatticesTheory
variable (K : Type) [Field K] [NumberField K] [StarRing K] {n : ℕ}

theorem Formalism.L2.Col.brp_lidx_delK (lam : DomWeight n) (M : Submodule (𝓞 K) (Fin n → K)) (hM : Submodule.IsLattice K M)
    (w : HeightOneSpectrum (𝓞 K)) (B : GL (Fin n) K) (hB : IsBasisAt w M B) :
    lidx w.asIdeal (stdDelL K lam) (delK (oneW lam) fun _ => M) = vAdd w (chiW K lam B) := by sorry
