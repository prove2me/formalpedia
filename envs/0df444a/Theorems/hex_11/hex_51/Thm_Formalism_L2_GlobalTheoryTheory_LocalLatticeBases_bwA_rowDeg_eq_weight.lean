-- Prove2me | Theorems.hex_11.hex_51.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwA_rowDeg_eq_weight
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwA_rowDeg_eq_weight
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:09:55.563126+00:00
-- url     : https://prove2.me/theorems/115106cc-0049-5d08-bfe5-91d4ba906d54
-- title:
--   Local Lattice Bases: bw A row Deg eq weight
-- statement:
--   The Local Lattice Bases construction uses the bw A row Deg eq weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/BwAValIntegralNonneg.lean#L479-L491
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/BwAValIntegralNonneg.lean#L479-L491

import Definitions.hex_84.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionOfSubIntegral
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_15.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_BwAValIntegralNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField
variable (D : D7) (u : D.what₂.Word)

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwA_rowDeg_eq_weight {r n : ℕ} (m : Fin r × Fin n →₀ ℕ) (a : Fin r) :
    Formalism.GradedWeylDivisibility.rowDeg m a = Finsupp.weight (Formalism.GradedWeylDivisibility.rowW r n) m a := by sorry
