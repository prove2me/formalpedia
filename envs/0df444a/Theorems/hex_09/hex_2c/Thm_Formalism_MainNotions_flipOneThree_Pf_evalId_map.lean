-- Prove2me | Theorems.hex_09.hex_2c.Thm_Formalism_MainNotions_flipOneThree_Pf_evalId_map
-- name    : Formalism.MainNotions.flipOneThree.Pf.evalId_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:36:59.818194+00:00
-- url     : https://prove2.me/theorems/092c97af-77ff-5100-a1de-ce590fb87fda
-- title:
--   Pf: eval Id map
-- statement:
--   The Pf construction uses the eval Id map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/NuOfLoZero.lean#L364-L372
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/NuOfLoZero.lean#L364-L372

import Definitions.hex_13.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CoeffSumMonomialLinear
import Definitions.hex_de.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_MemInvariantSectionsIffIntegral
import Definitions.hex_75.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_NuOfLoZero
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

theorem Formalism.MainNotions.flipOneThree.Pf.evalId_map {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (k n : ℕ) (h : MvPolynomial (Fin k × Fin n) A) :
    eval (idPoint B k n) (map ψ h) = ψ (eval (idPoint A k n) h) := by sorry
