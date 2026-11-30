-- Prove2me | Theorems.hex_10.hex_ef.Thm_Formalism_MainNotions_TestSideCounting_comm_A
-- name    : Formalism.MainNotions.TestSideCounting.comm_A
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:49:53.387644+00:00
-- url     : https://prove2.me/theorems/10ef4d23-d322-5876-8278-5b2df46d4e0d
-- title:
--   Test Side Counting: comm A
-- statement:
--   The Test Side Counting construction uses the comm A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/LetterRowOperator.lean#L30-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/LetterRowOperator.lean#L30-L47

import Definitions.hex_56.hex_85.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FRSmulRight
import Definitions.hex_76.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_LetterRowOperator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.GradedWeylDivisibility
open Formalism.L2.G.Model (theta Hd nuL)
open Formalism.L2.G.Model.TS (fockR)
set_option maxHeartbeats 1000000

theorem Formalism.MainNotions.TestSideCounting.comm_A (hAdj : RestAdj) (hT : RestTheta) (hR : RestRep) {K : Type} [Field K] [CharZero K] {m : ℕ} (hm : 1 ≤ m)
    (vec : Bool) (d : ℕ)
    (A : MvPolynomial (Fin (m + 1) × Fin (m + 1)) K → MvPolynomial (Fin (m + 1) × Fin (m + 1)) K → Module.End K (VV K m d))
    (hA : ∀ β s P Q, fockR (thV K m vec d (A β s P)) (thV K m vec d Q) = fockR (thV K m vec d P * s) (thV K m vec d Q * β))
    (a b : Fin (m + 1)) (β s : MvPolynomial (Fin (m + 1) × Fin (m + 1)) K) :
    letterRowOperator K m vec d a b * A β s - A β s * letterRowOperator K m vec d a b = A β (RE K (m + 1) a b s) - A (RE K (m + 1) b a β) s := by sorry
