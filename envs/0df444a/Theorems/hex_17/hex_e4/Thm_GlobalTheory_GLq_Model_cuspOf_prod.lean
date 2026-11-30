-- Prove2me | Theorems.hex_17.hex_e4.Thm_GlobalTheory_GLq_Model_cuspOf_prod
-- name    : GlobalTheory.GLq.Model.cuspOf_prod
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:13:09.651503+00:00
-- url     : https://prove2.me/theorems/17e47063-a280-417d-8f92-09d59937316d
-- title:
--   Model: cusp Of prod
-- statement:
--   The Model construction uses the cusp Of prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MemRootsBarXSubC.lean#L255-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MemRootsBarXSubC.lean#L255-L268

import Mathlib
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_a4.hex_47.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemRootsBarXSubC
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.Model
open Polynomial Formalism.CyclotomicNorms
variable (g : ℕ) [hg : Fact g.Prime]
open Formalism.MainNotions.ArithmeticCylinders
variable {g}

theorem GlobalTheory.GLq.Model.cuspOf_prod (L : LabelDatum g) (Q : List ((ZMod g)[X] × Pc g)) (h : ∀ p ∈ Q, IsCuspOf L p.1 p.2.2) :
    (Q.map Prod.fst).prod.Monic ∧ (Q.map Prod.fst).prod.natDegree = degL (Q.map Prod.snd) ∧
      (Q.map Prod.fst).prod.coeff 0 ≠ 0 := by sorry
