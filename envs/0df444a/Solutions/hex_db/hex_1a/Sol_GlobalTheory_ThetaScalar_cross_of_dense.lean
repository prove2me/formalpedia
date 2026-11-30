-- Prove2me | solution 1 for GlobalTheory.ThetaScalar.cross_of_dense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:57:47.425502+00:00
-- url     : https://prove2.me/submissions/da7abb94-50b7-4817-abbc-79455f5d2e8a

import Mathlib
import Definitions.hex_bd.hex_2c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SquareUnits
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Theorems.hex_0a.hex_c7.Thm_GlobalTheory_ThetaScalar_sval_eq_zero
import Theorems.hex_fb.hex_14.Thm_GlobalTheory_ThetaScalar_secVal_add
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec
import Theorems.hex_13.hex_87.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionArithmetic_sval_mulSec
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_52.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_formEq_of_add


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaScalar
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
  ReciprocityTheory.ChartRestriction.G.H1.SectionArithmetic ReciprocityTheory.ChartRestriction.G.H1.SquareUnits
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {k : ℤ} {T : Over S}
namespace GlobalTheory.ThetaScalar
theorem _root_.solution (hL : L.IsLB) (θ : ThetaGrp A L k T) {I : Type*} {Z : Scheme.{0}} (z : Z)
    (r : I → (Z ⟶ (T ⊗ A).left)) (J₀ : (Z ⟶ A.left) → L.ι) (hJ₀ : Good L z J₀)
    (dense : ∀ u : LB.Sec (LPow A L (k + k) T), (∀ i, secVal u (r i) z J₀ = 0) → ∀ j, u.f j = 0)
    (ratio : ∀ s t : LB.Sec (LPow A L k T), ∀ i,
      secVal s (r i ≫ (translT A θ.pt).left) z J₀ * secVal t (r i) z J₀ =
        secVal t (r i ≫ (translT A θ.pt).left) z J₀ * secVal s (r i) z J₀)
    (s s' t t' : LB.Sec (LPow A L k T)) (hs : ActVal θ s s') (ht : ActVal θ t t') (y : (T ⊗ A).left)
    (J : ((T ⊗ A).left ⟶ A.left) → L.ι) (hJ : Good L y J) :
    secVal s' (𝟙 _) y J * secVal t (𝟙 _) y J = secVal t' (𝟙 _) y J * secVal s (𝟙 _) y J := by
  have mul : ∀ a b : LB.Sec (LPow A L k T), ∃ u : SecM A L (k + k) T,
      ∀ (Z : Scheme.{0}) (r : Z ⟶ (T ⊗ A).left) (z : Z) J, Good L z J →
        secVal (SecM.toSec A u) r z J = secVal a r z J * secVal b r z J := fun a b => by
    obtain ⟨u, hu⟩ := exists_sec hL (K' := Fin 1) (φ' := fun _ => (snd T A).left) (ε' := fun _ => k + k)
      (formEq_of_add fun U _ h => by simp [Fintype.sum_sum_type, add_smul, two_nsmul])
      (mulSec (K := Fin 1) (φ := fun _ => (snd T A).left) (ε := fun _ => k) (K' := Fin 1)
        (φ' := fun _ => (snd T A).left) (ε' := fun _ => k) a b)
    exact ⟨SecM.ofSec A u, fun Z r z J hJ => (hu Z r z J hJ).trans (sval_mulSec _ _ r z hJ)⟩
  obtain ⟨u, hu⟩ := mul s' t
  obtain ⟨v, hv⟩ := mul t' s
  have sub : ∀ (Z : Scheme.{0}) (r : Z ⟶ (T ⊗ A).left) (z : Z) J, Good L z J →
      secVal (SecM.toSec A (u - v)) r z J = secVal s' r z J * secVal t r z J - secVal t' r z J * secVal s r z J :=
    fun Z r z J hJ => by
      rw [← hu Z r z J hJ, ← hv Z r z J hJ, eq_sub_iff_add_eq, ← secVal_add _ _ r z hJ, sub_add_cancel]
  have h0 := dense (SecM.toSec A (u - v)) fun i => by
    rw [sub _ _ z J₀ hJ₀, hs _ _ z J₀ hJ₀, ht _ _ z J₀ hJ₀, _root_.mul_assoc, ratio, _root_.mul_assoc, sub_self]
  rw [← sub_eq_zero, ← sub _ _ y J hJ]
  exact sval_eq_zero (K := Fin 1) (φ := fun _ => (snd T A).left) (ε := fun _ => k + k) _ h0 _ y hJ
end GlobalTheory.ThetaScalar
