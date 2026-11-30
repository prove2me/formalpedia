-- Prove2me | solution 1 for UpperTheory.V.K.two_mul_cOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:41:32.774972+00:00
-- url     : https://prove2.me/submissions/3db30368-ae9f-4300-b953-7ba826c12776

import Definitions.hex_fa.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_TorsBoundPow
import Definitions.hex_0a.hex_f6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_Bridge
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.GaloisCohomology
open scoped TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.K
namespace UpperTheory.V.K
theorem _root_.solution (m : ℕ) : 2 * cOne m = m * (m + 5) := by
  induction m with
  | zero => simp [cOne]
  | succ m ih =>
    unfold cOne at ih ⊢
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    ring
end UpperTheory.V.K
