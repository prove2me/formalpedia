-- Prove2me | Theorems.hex_36.hex_8a.Thm_Formalism_MainNotions_flipOneThree_Pf_hw_prim
-- name    : Formalism.MainNotions.flipOneThree.Pf.hw_prim
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:00:36.021467+00:00
-- url     : https://prove2.me/theorems/368ab4fe-6f80-5bcc-8f7a-b19a8d756d22
-- title:
--   Pf: hw prim
-- statement:
--   The Pf construction uses the hw prim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/MemInvariantSectionsIffIntegral.lean#L236-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/MemInvariantSectionsIffIntegral.lean#L236-L258

import Definitions.hex_ec.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudADef
import Definitions.hex_17.hex_50.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudIso
import Definitions.hex_15.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_MemInvariantSectionsTwoWeightIff
import Definitions.hex_19.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CcDualWtAnti
import Definitions.hex_0e.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_Tensor
import Definitions.hex_be.hex_cf.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDrowLemmas
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_de.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_MemInvariantSectionsIffIntegral
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
variable {O K : Type} [CommRing O] [Field K] [Algebra O K]

theorem Formalism.MainNotions.flipOneThree.Pf.hw_prim [IsLocalRing O] (hinj : Function.Injective (algebraMap O K)) (w : O)
    (hw' : w ∈ IsLocalRing.maximalIdeal O) (k : ℕ) (ν : Fin k → ℕ) :
    ¬ ∃ y ∈ intO O k ν, hw K (le_refl k) ν = w • y := by sorry
