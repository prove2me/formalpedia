-- Prove2me | solution 1 for UpperTheory.GalC.Alg.act_eq_zero_of_qK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:23:40.470612+00:00
-- url     : https://prove2.me/submissions/dd245676-49d6-4ccc-bee6-b6cddc718efd

import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_dc.hex_76.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_ActEqZeroOfQK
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
noncomputable section
open UpperTheory UpperTheory.GalC UpperTheory.GalC.Alg
open Formalism.BasicNotions TensorProduct
variable {O X M : Type} [CommRing O] [IsDomain O] [AddCommGroup M] [Module O M]
  (T : Subalgebra O (X → O)) (act : T →ₐ[O] Module.End O M) (S : Set X)
namespace UpperTheory.GalC.Alg
theorem _root_.solution {v : FractionRing O ⊗[O] M} (hv : qK T act S v = 0) (f : T)
    (hf : ∀ y, y ∉ S → (f : X → O) y = 0) : (act f).baseChange (FractionRing O) v = 0 := by
  let l : cutM T act S →ₗ[O] M := (outM T act S).liftQ (act f) fun m hm => (mem_outM T act S).1 hm f hf
  have : ∀ u, (act f).baseChange (FractionRing O) u = l.baseChange (FractionRing O) (qK T act S u) := fun u => by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a m => rfl
    | add u v hu hv => simp only [map_add, hu, hv]
  rw [this, hv, map_zero]
end UpperTheory.GalC.Alg
