-- Prove2me | Theorems.hex_40.hex_81.Thm_Formalism_L2_Col_localization_delK_eq_map
-- name    : Formalism.L2.Col.localization_delK_eq_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:01:09.855315+00:00
-- url     : https://prove2.me/theorems/408128c1-8a4b-5d57-8834-eae9a4a33596
-- title:
--   Col: localization del K eq map
-- statement:
--   The Col construction uses the localization del K eq map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrpColLatOneSpan.lean#L68-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrpColLatOneSpan.lean#L68-L84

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

theorem Formalism.L2.Col.localization_delK_eq_map (lam : DomWeight n) (M : Submodule (𝓞 K) (Fin n → K)) (hM : Submodule.IsLattice K M)
    (w : HeightOneSpectrum (𝓞 K)) (B : GL (Fin n) K) (hB : IsBasisAt w M B) :
    localization₂ w.asIdeal (delK (oneW lam) fun _ => M) =
      (localization₂ w.asIdeal (stdDelL K lam)).map ((rhoK (oneW lam) (fun _ => B)).restrictScalars (𝓞 K)) := by sorry
