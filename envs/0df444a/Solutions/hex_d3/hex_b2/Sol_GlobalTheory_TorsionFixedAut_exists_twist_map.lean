-- Prove2me | solution 1 for GlobalTheory.TorsionFixedAut.exists_twist_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:26:14.059771+00:00
-- url     : https://prove2.me/submissions/932a5d60-d8f6-4a1a-8dce-9aff671a20ed

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_b6.hex_79.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_EqIdOfFixesTorsion
import Theorems.hex_e7.hex_d4.Thm_GlobalTheory_TorsionFixedAut_exists_twist_sec
import Theorems.hex_49.hex_ef.Thm_GlobalTheory_TorsionFixedAut_sval_add
import Theorems.hex_f6.hex_ed.Thm_GlobalTheory_TorsionFixedAut_sval_smul
import Theorems.hex_28.hex_f1.Thm_GlobalTheory_TorsionFixedAut_secM_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.TorsionFixedAut
open ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {T : Over S}
variable (σ : A ⟶ A) (c : LB.Gen (LB.LinComb L (K := Fin 2) ![σ.left, 𝟙 A.left] ![1, -1]))
namespace GlobalTheory.TorsionFixedAut
theorem _root_.solution (hL : L.IsLB) (hc : c.IsGen) (k : ℤ) (T : Over S) :
    ∃ F : SecM A L k T →ₗ[Γ(T.left, ⊤)] SecM A L k T, ∀ (v) (Z : Scheme.{0}) (r : Z ⟶ (T ⊗ A).left) (z : Z) (J),
      Good L z J →
      secVal (SecM.toSec A (F v)) r z J =
        secVal (SecM.toSec A v)
          (r ≫ (T ◁ σ).left) z J * ((val c (r ≫ (snd T A).left) z J ^ k)⁻¹).val := by
  choose F hF using fun v : SecM A L k T => exists_twist_sec c hL hc (φ' := fun _ : Fin 1 => (snd T A).left)
    (fun _ : Fin 1 => (snd T A).left) (ε := fun _ => k) (T ◁ σ).left
    (fun _ => by rw [← Over.comp_left, whiskerLeft_snd, Over.comp_left]) (SecM.toSec A v)
  have hF' : ∀ (v) (Z : Scheme.{0}) (r : Z ⟶ (T ⊗ A).left) (z : Z) (J), Good L z J →
      secVal
        (SecM.toSec A (SecM.ofSec A (F v))) r z J =
        secVal (SecM.toSec A v)
          (r ≫ (T ◁ σ).left) z J * ((val c (r ≫ (snd T A).left) z J ^ k)⁻¹).val := fun v Z r z J hJ =>
    (hF v Z r z J hJ).trans (by rw [Fintype.prod_unique]; rfl)
  refine ⟨⟨⟨fun v => SecM.ofSec A (F v), fun v w => secM_ext hL fun y J hJ => ?_⟩,
    fun a v => secM_ext hL fun y J hJ => ?_⟩, hF'⟩
  · rw [sval_add _ _ _ _ hJ, hF' _ _ _ _ _ hJ, hF' _ _ _ _ _ hJ, hF' _ _ _ _ _ hJ, sval_add _ _ _ _ hJ, add_mul]
  · have e : (𝟙 (T ⊗ A).left ≫ (T ◁ σ).left) ≫ (fst T A).left = 𝟙 _ ≫ (fst T A).left := by
      rw [Category.assoc, ← Over.comp_left, whiskerLeft_fst]
    refine (hF' _ _ _ _ _ hJ).trans (Eq.trans ?_ (sval_smul a (SecM.ofSec A (F v)) _ y hJ).symm)
    rw [hF' _ _ _ _ _ hJ, sval_smul a v _ y hJ, e, _root_.mul_assoc]
end GlobalTheory.TorsionFixedAut
