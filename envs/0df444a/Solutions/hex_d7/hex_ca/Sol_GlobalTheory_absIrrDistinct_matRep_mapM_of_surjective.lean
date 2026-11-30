-- Prove2me | solution 1 for GlobalTheory.absIrrDistinct_matRep_mapM_of_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:19:27.62805+00:00
-- url     : https://prove2.me/submissions/9206932a-96dc-4911-9987-0ac4119376d9

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_09.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AbsIrrDistinctMapSurjective
import Theorems.hex_f9.hex_5e.Thm_GlobalTheory_absIrrDistinct_of_semilinearEquiv
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ {k Γ : Type} [Field k] [Group Γ] {L : Type} [Field L] (f : k →+* L), Function.Surjective f → ∀ {a : ℕ} (M : Γ →* Matrix (Fin a) (Fin a) k), AbsIrrDistinct (matRep M) → AbsIrrDistinct (matRep (mapM f M)) := by
  intro k Γ _ _ L _ f hf a M h
  let s : k ≃+* L := RingEquiv.ofBijective f ⟨f.injective, hf⟩
  haveI := RingHomInvPair.of_ringEquiv s
  haveI := RingHomInvPair.of_ringEquiv_symm s
  let E : (Fin a → k) ≃ₛₗ[(s : k →+* L)] (Fin a → L) :=
    { toFun := fun v i => s (v i)
      invFun := fun v i => s.symm (v i)
      map_add' := fun v w => by ext i; simp
      map_smul' := fun c v => by ext i; simp
      left_inv := fun v => by ext i; simp
      right_inv := fun v => by ext i; simp }
  refine absIrrDistinct_of_semilinearEquiv _ _ E ?_ h
  intro g v
  ext i
  exact RingHom.map_mulVec f (M g) v i
end GlobalTheory
