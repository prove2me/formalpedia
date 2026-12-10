-- Prove2me | Theorems.hex_01.hex_2f.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_pow
-- name    : Formalism.MainNotions.Proposition5Numerics.IsMH.pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T20:43:35.982998+00:00
-- url     : https://prove2.me/theorems/012f68b9-a511-5ab8-a826-25356fbe6e31
-- title:
--   Is MH: pow
-- statement:
--   The Is MH construction uses the pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MemSupportSumMonomial.lean#L67-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MemSupportSumMonomial.lean#L67-L75

import Definitions.hex_96.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ValLamOfSubset
import Definitions.hex_48.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MemSupportSumMonomial
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G
variable {A : Type*} [CommRing A] {ι : Type*} {n : ℕ}

theorem Formalism.MainNotions.Proposition5Numerics.IsMH.pow {P : MvPolynomial (ι × Fin n) A} {δ : ι → ℕ} (hP : IsMH P δ) (b : ℕ) :
    IsMH (P ^ b) (fun i => b * δ i) := by sorry
