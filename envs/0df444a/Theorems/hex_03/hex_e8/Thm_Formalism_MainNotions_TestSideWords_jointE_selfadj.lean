-- Prove2me | Theorems.hex_03.hex_e8.Thm_Formalism_MainNotions_TestSideWords_jointE_selfadj
-- name    : Formalism.MainNotions.TestSideWords.jointE_selfadj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T07:09:06.878213+00:00
-- url     : https://prove2.me/theorems/03e8b4bc-f722-5e30-81b2-f9a7b1093fd7
-- title:
--   Test Side Words: joint E selfadj
-- statement:
--   The Test Side Words construction uses the joint E selfadj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/CommPresIsoSub.lean#L194-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/CommPresIsoSub.lean#L194-L200

import Definitions.hex_aa.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_PlaneCoeff
import Definitions.hex_c3.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_CommPresIsoSub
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
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (E : ι → GLOps n K V) (ee : ι → (Fin n → ℤ) → Module.End K V)
variable {E ee}

theorem Formalism.MainNotions.TestSideWords.jointE_selfadj (hcomm : ∀ i i' mu mu', ee i mu * ee i' mu' = ee i' mu' * ee i mu) (B : V → V → K)
    (hB : ∀ i mu F G, B (ee i mu F) G = B F (ee i mu G)) (ka : ι → Fin n → ℤ) (F G : V) :
    B (jointE ee ka F) G = B F (jointE ee ka G) := by sorry
