-- Prove2me | Theorems.hex_26.hex_27.Thm_Formalism_L2_GlobalTheoryTheory_Br_unitary_of_two_on
-- name    : Formalism.L2.GlobalTheoryTheory.Br.unitary_of_two_on
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T20:54:25.824891+00:00
-- url     : https://prove2.me/theorems/2627b4ab-bfe0-5259-9329-32aebbf3b6ea
-- title:
--   Br: unitary of two on
-- statement:
--   The Br construction uses the unitary of two on property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/BlockActEqBlkRow.lean#L22-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/BlockActEqBlkRow.lean#L22-L39

import Definitions.hex_5d.hex_55.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_MapBrTenL
import Definitions.hex_25.hex_9e.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NormBoundOfClasses
import Definitions.hex_92.hex_19.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_BlockActEqBlkRow
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open MvPolynomial Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Matrix
variable {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.Br.unitary_of_two_on (G o1 o2 : Matrix (Fin n) (Fin n) ℂ) (h1 : o1ᴴ * G * o1 = 1) (h2 : o2ᴴ * G * o2 = 1) :
    (o1⁻¹ * o2) * (o1⁻¹ * o2)ᴴ = 1 ∧ ‖(o1⁻¹ * o2).det‖ = 1 ∧ o2 = o1 * (o1⁻¹ * o2) := by sorry
