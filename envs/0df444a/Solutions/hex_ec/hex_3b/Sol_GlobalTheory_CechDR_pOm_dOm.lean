-- Prove2me | solution 1 for GlobalTheory.CechDR.pOm_dOm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T17:36:24.695572+00:00
-- url     : https://prove2.me/submissions/e9bae013-14f9-46c5-9a7a-17401135902f

import Mathlib
import Definitions.hex_8e.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneFormMapEqKaehlerDifferentialMap
import Definitions.hex_2c.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CechDeRhamTotalDifferentialOneFunctionPart
import Theorems.hex_8f.hex_06.Thm_GlobalTheory_CechDR_SemiHom_mOm_dOm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory KaehlerDifferential
open GlobalTheory GlobalTheory.CechDR
open CatCoh
universe v u v' u' v'' u''
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (F : C ⥤ CommAlgCat.{0} R)
variable {T T' T'' : C} (φ : T ⟶ T') (ψ : T' ⟶ T'')
namespace GlobalTheory.CechDR
theorem _root_.solution {j : ℕ} (x : Om R (F.obj T) j) :
    pOm F (j + 1) φ (dOm R _ j x) = dOm R _ j (pOm F j φ x) := by
  unfold pOm
  exact (semiHom_mp F φ).mOm_dOm x
end GlobalTheory.CechDR
