-- Prove2me | Theorems.hex_0e.hex_55.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_segPPB_paths
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.segPPB_paths
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:43:20.267587+00:00
-- url     : https://prove2.me/theorems/0e55a447-9b0d-5c35-9f3b-f8a59fa5badf
-- title:
--   Standard Monomial Space: seg PPB paths
-- statement:
--   The Standard Monomial Space construction uses the seg PPB paths property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L2043-L2050
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L2043-L2050

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
open Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.CovariantDegrees
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) (j : ℤ)

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.segPPB_paths (D : Formalism.BasicNotions.D7) (hB1 : Formalism.MainNotions.CovariantDegrees.RotatedSumBound D) [NeZero r] {K : ℕ} [NeZero K]
    (hK : segN F j + r ≤ K) (m : ℤ → ℤ) (th : ℤ → ℝ) (B : Fin (segN F j) → ℕ)
    (q : (Fin (segN F j + 1) → Fin r → ℤ) × (Fin (segN F j + 1) → Fin K → ℤ))
    (hq : q ∈ segPPB F j K m th B) :
    ∃ b' b'' : Fin (segN F j) → ℕ, b' + b'' = B ∧ (∃ P1 : PPath r (segN F j) (segLL F j) b', P1.mu = q.1) ∧
      ∃ P2 : PPath K (segN F j) (segLL F j) b'', P2.mu = q.2 := by sorry
