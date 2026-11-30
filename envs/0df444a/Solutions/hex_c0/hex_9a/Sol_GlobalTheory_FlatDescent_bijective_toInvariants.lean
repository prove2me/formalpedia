-- Prove2me | solution 1 for GlobalTheory.FlatDescent.bijective_toInvariants
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-24T15:45:31.423253+00:00
-- url     : https://prove2.me/submissions/6b282fb1-e193-42ab-ba6e-a9bb1f2ca4eb

import Mathlib
import Definitions.hex_f5.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SpanSingletonEqTopIffIsUnitOfIsBaseChange
import Definitions.hex_e0.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_MemHomogIffIsHomogeneous
import Definitions.hex_4f.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueBaseChangeEqOfMem
import Theorems.hex_29.hex_25.Thm_GlobalTheory_FlatDescent_isDescentDatum_canonical
import Theorems.hex_dc.hex_18.Thm_GlobalTheory_FlatDescent_IsDescentDatum_bijective_extend
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_56.hex_15.Thm_GlobalTheory_SymAlg_baseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.SymAlg.baseChangeEquiv_tmul



set_option autoImplicit false
open TensorProduct
open GlobalTheory
open GlobalTheory.FlatDescent
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  {N : Type*} [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]
  {N' : Type*} [AddCommGroup N'] [Module A N'] [Module B N'] [IsScalarTower A B N']
variable (B) (M : Type*) [AddCommGroup M] [Module A M]
namespace GlobalTheory.FlatDescent
theorem _root_.solution [Module.FaithfullyFlat A B] :
    Function.Bijective (toInvariants (A := A) B M) := by
  rw [← Module.FaithfullyFlat.lTensor_bijective_iff_bijective A B,
    ← Function.Bijective.of_comp_iff' (isDescentDatum_canonical (A := A) B M).bijective_extend]
  convert Function.bijective_id
  ext x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp_all
  | tmul b m => simp [smul_tmul']
end GlobalTheory.FlatDescent
