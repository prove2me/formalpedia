-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.nonempty_cechH_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T06:42:43.889081+00:00
-- url     : https://prove2.me/submissions/ae272a59-17a4-4b4a-8cbd-bd1e1e652767

import Mathlib
import Definitions.hex_cd.hex_94.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_Cartan
import Definitions.hex_31.hex_91.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechToDerived
import Definitions.hex_8c.hex_1a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_SheafH
import Definitions.hex_e2.hex_15.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechLeray
import Theorems.hex_b5.hex_42.Thm_GroundTheory_Arith_SchemeCoh_surjective_of_goodAcyclic
import Theorems.hex_bd.hex_f5.Thm_GroundTheory_Arith_SchemeCoh_goodAcyclic_of_shortExact
import Theorems.hex_37.hex_ac.Thm_GroundTheory_Arith_SchemeCoh_isCechShortExact_of_surjective
import Theorems.hex_ca.hex_64.Thm_GroundTheory_Arith_SchemeCoh_nonempty_cechH_one_equiv
import Theorems.hex_48.hex_5f.Thm_GroundTheory_Arith_SchemeCoh_cechAcyclic_of_injective
import Theorems.hex_e9.hex_e3.Thm_GroundTheory_Arith_SchemeCoh_injectiveSequence_shortExact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
noncomputable section
open CategoryTheory Opposite TopologicalSpace Limits Abelian
universe w w' u
variable {X : TopCat.{u}}
variable {ι : Type w} [HasExt.{w'} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
  {B : Opens X → Prop} {Good : ∀ {κ : Type u}, Opens X → (κ → Opens X) → Prop}
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (hC : IsCoverSystem B Good) (U : ι → Opens X) (hU : iSup U = ⊤)
    (hUB : ∀ {n : ℕ} (i : Fin (n + 1) → ι), B (inter U i)) (n : ℕ)
    (G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (hG : GoodAcyclic B Good G) :
    Nonempty (cechH G.obj U n ≃+ Sheaf.H.{w'} G n) := by
  cases n with
  | zero => exact ⟨cechHZeroEquivH G U hU⟩
  | succ n =>
    induction n generalizing G with
    | zero =>
      have hS := injectiveSequence_shortExact G
      have hI : CechAcyclic (injectiveSequence G).X₂.obj U :=
        @cechAcyclic_of_injective X (injectiveSequence G).X₂
          (inferInstanceAs (Injective (Injective.under G))) ι U
      exact nonempty_cechH_one_equiv hS U hU (isCechShortExact_of_surjective hS U
        fun i => surjective_of_goodAcyclic hC hS hG _ (hUB i)) hI
    | succ m ih =>
      have hS := injectiveSequence_shortExact G
      have hI : CechAcyclic (injectiveSequence G).X₂.obj U :=
        @cechAcyclic_of_injective X (injectiveSequence G).X₂
          (inferInstanceAs (Injective (Injective.under G))) ι U
      have hSC := isCechShortExact_of_surjective hS U
        fun i => surjective_of_goodAcyclic hC hS hG _ (hUB i)
      have hQ : GoodAcyclic B Good (injectiveSequence G).X₃ :=
        goodAcyclic_of_shortExact hC hS hG fun κ V =>
          @cechAcyclic_of_injective X (injectiveSequence G).X₂
            (inferInstanceAs (Injective (Injective.under G))) κ V
      obtain ⟨e⟩ := ih _ hQ
      exact ⟨((hSC.deltaEquiv hI m).symm.trans e).trans (hDeltaEquiv hS m)⟩
end GroundTheory.Arith.SchemeCoh
