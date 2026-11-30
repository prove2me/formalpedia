-- Prove2me | Theorems.hex_3e.hex_f3.Thm_Formalism_MainNotions_flipOneThree_Pf_rowA_map
-- name    : Formalism.MainNotions.flipOneThree.Pf.rowA_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:05:00.524307+00:00
-- url     : https://prove2.me/theorems/3ef3c2a3-c313-5567-b2d5-03d39ea44b7c
-- title:
--   Pf: row A map
-- statement:
--   The Pf construction uses the row A map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/NuOfLoZero.lean#L195-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/NuOfLoZero.lean#L195-L199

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

theorem Formalism.MainNotions.flipOneThree.Pf.rowA_map {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {k n : ℕ} (a : Fin k)
    (f : MvPolynomial (Fin k × Fin n) A) (d : ℕ) (hf : RowA a f d) : RowA a (map φ f) d := by sorry
