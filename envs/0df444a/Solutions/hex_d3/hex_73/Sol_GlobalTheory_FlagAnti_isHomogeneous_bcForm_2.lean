-- Prove2me | solution 2 for GlobalTheory.FlagAnti.isHomogeneous_bcForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:47:49.006131+00:00
-- url     : https://prove2.me/submissions/17af799c-5b7c-4034-ab1e-dec58e260202

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_71.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RenameSwapAtMonomial
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagAnti
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
open GlobalTheory.FlagForm
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.FlagAnti
theorem _root_.solution (τ : ι) : (bcForm τ : FormPol ι N).IsHomogeneous 1 := by
  unfold bcForm
  refine IsHomogeneous.sum _ _ _ fun a _ => IsHomogeneous.sum _ _ _ fun b _ => ?_
  split_ifs
  · exact isHomogeneous_X _ _
  · exact isHomogeneous_zero _ _ _
end GlobalTheory.FlagAnti
