-- Prove2me | Theorems.hex_21.hex_67.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasseRp_tmul
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.hasseRp_tmul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:12:21.948052+00:00
-- url     : https://prove2.me/theorems/2167b69d-8925-494f-858d-46c54131cca8
-- title:
--   Etale Weight Gaps: hasse Rp tmul
-- statement:
--   The Etale Weight Gaps construction uses the hasse Rp tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L620-L622
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L620-L622

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_HasseKpAlgebraMapKl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module TensorProduct
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
open Finset.HasAntidiagonal
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) (N : ℕ)
variable {N}

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.hasseRp_tmul (β : Idx D j N →₀ ℕ) (k : Kp X la N) (v : X.Vl la) :
    hasseRp X la N β (k ⊗ₜ[X.Kl la] v : Kp X la N ⊗[X.Kl la] X.Vl la) =
      (hasseKp X la N β k ⊗ₜ[X.Kl la] v : Kp X la N ⊗[X.Kl la] X.Vl la) := by sorry
