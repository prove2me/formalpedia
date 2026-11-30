-- Prove2me | Theorems.hex_16.hex_f2.Thm_Formalism_MainNotions_flipOneThree_Pf_prod_bE_smul
-- name    : Formalism.MainNotions.flipOneThree.Pf.prod_bE_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:27:45.576069+00:00
-- url     : https://prove2.me/theorems/16f2064a-18cc-5b4f-a4e8-a7dd94d0451f
-- title:
--   Pf: prod b E smul
-- statement:
--   The Pf construction uses the prod b E smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/LamPolySmulRight.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/LamPolySmulRight.lean#L35-L37

import Definitions.hex_25.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudIsoDef
import Definitions.hex_0e.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_Tensor
import Definitions.hex_46.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TensorKP
import Definitions.hex_62.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FunctorComparisonOfSingleWeight
import Definitions.hex_0f.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_LamPolySmulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
variable {K : Type} [Field K] {S α : Type} [Fintype S]

theorem Formalism.MainNotions.flipOneThree.Pf.prod_bE_smul {k n : ℕ} (a : S → K) (f : S → MvPolynomial (Fin k × Fin n) K) :
    ∏ s, blockEmb K s (a s • f s) = (∏ s, a s) • ∏ s, blockEmb K s (f s) := by sorry
