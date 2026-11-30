-- Prove2me | Theorems.hex_47.hex_16.Thm_GlobalTheory_TraceBinom_pow_succ_apply_path
-- name    : GlobalTheory.TraceBinom.pow_succ_apply_path
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:20:20.920387+00:00
-- url     : https://prove2.me/theorems/4716efeb-8fb5-5a9c-914d-02b3b1c2a338
-- title:
--   Trace Binom: pow succ apply path
-- statement:
--   The Trace Binom construction uses the pow succ apply path property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ProdShiftedCyclicWordExpansion.lean#L10-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ProdShiftedCyclicWordExpansion.lean#L10-L26

import Mathlib
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_42.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdShiftedCyclicWordExpansion
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.TraceBinom
variable {R : Type} [Ring R] {n : ℕ}

theorem GlobalTheory.TraceBinom.pow_succ_apply_path (M : Matrix (Fin n) (Fin n) R) (m : ℕ) (i j : Fin n) :
    (M ^ (m + 1)) i j = ∑ a : Fin m → Fin n,
      (List.ofFn fun l : Fin (m + 1) =>
        M ((Fin.cons i (Fin.snoc a j : Fin (m + 1) → Fin n) : Fin (m + 2) → Fin n) l.castSucc)
          ((Fin.cons i (Fin.snoc a j : Fin (m + 1) → Fin n) : Fin (m + 2) → Fin n) l.succ)).prod := by sorry
