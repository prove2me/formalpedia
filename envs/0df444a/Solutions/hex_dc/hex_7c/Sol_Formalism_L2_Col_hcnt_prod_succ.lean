-- Prove2me | solution 1 for Formalism.L2.Col.hcnt_prod_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T07:03:00.566354+00:00
-- url     : https://prove2.me/submissions/e71385d3-7d9e-481c-9895-84c170dc6027

import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_c8.hex_08.Def_Formalism_LocalToGlobal_Columns_HeckeSpCount

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
namespace Formalism.L2.Col
theorem _root_.solution (q : ℤ) (a i : ℕ) :
    ∏ j ∈ Finset.range (i + 1), (q ^ (a + 1) - q ^ j) =
      (q ^ (a + 1) - 1) * q ^ i * ∏ j ∈ Finset.range i, (q ^ a - q ^ j) := by
  rw [Finset.prod_range_succ']
  have h : ∀ j ∈ Finset.range i, (q ^ (a + 1) - q ^ (j + 1)) = q * (q ^ a - q ^ j) := by
    intro j _; ring
  rw [Finset.prod_congr rfl h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  ring
end Formalism.L2.Col
