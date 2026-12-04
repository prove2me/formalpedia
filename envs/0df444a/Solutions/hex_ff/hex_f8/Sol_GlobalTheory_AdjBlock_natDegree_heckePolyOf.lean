-- Prove2me | solution 1 for GlobalTheory.AdjBlock.natDegree_heckePolyOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:23:44.061432+00:00
-- url     : https://prove2.me/submissions/9523996c-6019-4834-9778-adf8f1c14288

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_0f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresBasic
import Definitions.hex_12.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalFamilyOrthogonalDecomposition
import Definitions.hex_8b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapRangeAdjointLeBlockSum
import Theorems.hex_c6.hex_f6.Thm_GlobalTheory_AdjBlock_coeff_heckePolyOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Formalism.L2 Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
open GlobalTheory GlobalTheory.AdjBlock
namespace GlobalTheory.AdjBlock
theorem _root_.solution {L : Type} [Field L] (n q : ℕ) (a : ℕ → L) : (Col.heckePolyOf n q a).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.2 fun k hk => by rw [coeff_heckePolyOf, if_neg (by omega)]
end GlobalTheory.AdjBlock
