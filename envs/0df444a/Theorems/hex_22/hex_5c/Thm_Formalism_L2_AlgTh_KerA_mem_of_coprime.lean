-- Prove2me | Theorems.hex_22.hex_5c.Thm_Formalism_L2_AlgTh_KerA_mem_of_coprime
-- name    : Formalism.L2.AlgTh.KerA.mem_of_coprime
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:15:22.936305+00:00
-- url     : https://prove2.me/theorems/225cef99-1791-5209-a171-8034065ecb75
-- title:
--   Ker A: mem of coprime
-- statement:
--   The Ker A construction uses the mem of coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/LinearSubstitutionDiagonal.lean#L22-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/LinearSubstitutionDiagonal.lean#L22-L34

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
open Formalism.L2.AlgTh.KerA
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem Formalism.L2.AlgTh.KerA.mem_of_coprime {Λ : AddSubgroup V} {m₁ m₂ : ℕ} (hcop : Nat.Coprime m₁ m₂) {w : V}
    (h1 : ((m₁ : ℂ)) • w ∈ Λ) (h2 : ((m₂ : ℂ)) • w ∈ Λ) : w ∈ Λ := by sorry
