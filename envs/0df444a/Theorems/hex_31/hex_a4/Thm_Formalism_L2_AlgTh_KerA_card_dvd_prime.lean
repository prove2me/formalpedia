-- Prove2me | Theorems.hex_31.hex_a4.Thm_Formalism_L2_AlgTh_KerA_card_dvd_prime
-- name    : Formalism.L2.AlgTh.KerA.card_dvd_prime
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:15:29.833031+00:00
-- url     : https://prove2.me/theorems/31a42781-28e6-5834-a433-a069af27e0a0
-- title:
--   Ker A: card dvd prime
-- statement:
--   The Ker A construction uses the card dvd prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/LinearSubstitutionDiagonal.lean#L236-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/LinearSubstitutionDiagonal.lean#L236-L253

import Definitions.hex_2b.hex_4f.Def_Formalism_LocalToGlobal_AlgebraicTheory_DefsKer
import Definitions.hex_0d.hex_bd.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_ScalarConst
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_02.hex_da.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_LinearSubstitutionDiagonal
import Theorems.hex_92.hex_d3.Thm_Formalism_L2_Th1_H_repsExist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (matH IsLat IsReps opU sumU taylorMv relIdx imgLat repsExist)
open Formalism.L2.Th1.G (linSub)
open KerA
open Formalism.L2.AlgTh.KerA

theorem Formalism.L2.AlgTh.KerA.card_dvd_prime {V : Type*} [AddCommGroup V] [Module ℂ V] (B Λ : AddSubgroup V) (m : ℕ) (S : Finset V)
    (hS : IsReps Λ (killIn (m : ℂ) B Λ) S) (q : ℕ) (hq : q.Prime) (hd : q ∣ S.card) : q ∣ m := by sorry
