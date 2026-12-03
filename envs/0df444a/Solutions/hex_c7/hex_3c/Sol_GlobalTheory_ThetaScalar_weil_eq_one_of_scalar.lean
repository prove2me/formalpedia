-- Prove2me | solution 1 for GlobalTheory.ThetaScalar.weil_eq_one_of_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:12:19.283719+00:00
-- url     : https://prove2.me/submissions/7dfedf02-3e07-40dc-9017-e73fdbb1c95e

import Mathlib
import Definitions.hex_bd.hex_2c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SquareUnits
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_ThetaScalar_eq_zero_of_sval
import Theorems.hex_51.hex_65.Thm_GlobalTheory_ThetaScalar_exists_actVal
import Theorems.hex_c9.hex_a6.Thm_GlobalTheory_ThetaScalar_translT_mul
import Theorems.hex_f5.hex_76.Thm_GlobalTheory_ThetaScalar_translT_one
import Theorems.hex_05.hex_a0.Thm_GlobalTheory_ThetaScalar_exists_comm_of_weilIs
import Theorems.hex_16.hex_6f.Thm_GlobalTheory_ThetaScalar_secVal_of_eq_mul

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
theorem _root_.solution [IsCommMonObj A] (hL : L.IsLB) (p : T.left) (hp : ∀ V : T.left.Opens, p ∈ V → V = ⊤)
    (hT : IsField Γ(T.left, ⊤)) [Nontrivial (SecM A L k T)] (θ : ThetaGrp A L k T) (a : Γ(T.left, ⊤))
    (hθ : ∀ s s', ActVal θ s s' → ∀ j, s'.f j = liftFun A _ a * s.f j)
    {y : T ⟶ A} {c : Γ(T.left, ⊤)ˣ} (h : WeilIs A L k θ.pt y c) : c = 1 := by
  by_contra hc
  obtain ⟨u, hu⟩ := hT.mul_inv_cancel (sub_ne_zero.2 fun e : (c : Γ(T.left, ⊤)) = 1 => hc (Units.ext e))
  obtain ⟨f, hf⟩ := exists_ne (0 : SecM A L k T)
  obtain ⟨θy, rfl, comm⟩ := exists_comm_of_weilIs hL p hp θ h
  refine hf (Subtype.ext (funext fun j => eq_zero_of_sval (K := Fin 1) (φ := fun _ => (snd T A).left)
    (ε := fun _ => k) hL (SecM.toSec A f) (fun z J hJ => ?_) j))
  set s := SecM.toSec A f
  obtain ⟨s₁, h₁⟩ := exists_actVal hL θy s
  obtain ⟨s₂, h₂⟩ := exists_actVal hL θ s₁
  obtain ⟨s₃, h₃⟩ := exists_actVal hL θ s
  let r := (translT A (θy.pt * θ.pt)⁻¹).left
  have r₁ : (r ≫ (translT A θ.pt).left) ≫ (translT A θy.pt).left = 𝟙 _ := by
    rw [← Over.comp_left, ← Over.comp_left, translT_mul, translT_mul, ← _root_.mul_assoc, mul_inv_cancel,
      translT_one, Over.id_left]
  have r₂ : (r ≫ (translT A θy.pt).left) ≫ (translT A θ.pt).left = 𝟙 _ := by
    rw [← Over.comp_left, ← Over.comp_left, translT_mul, translT_mul, ← _root_.mul_assoc, mul_comm θ.pt,
      mul_inv_cancel, translT_one, Over.id_left]
  have r₃ : (r ≫ (translT A θy.pt).left) ≫ (fst T A).left = r ≫ (fst T A).left := by
    rw [Category.assoc, ← Over.comp_left, translT, lift_fst]
  have a₁ := h₂ _ r z J hJ
  have a₃ := h₃ _ (r ≫ (translT A θy.pt).left) z J hJ
  rw [secVal_of_eq_mul (hθ _ _ h₂) r z hJ, h₁ _ _ z J hJ, h₁ _ _ z J hJ, r₁] at a₁
  rw [secVal_of_eq_mul (hθ _ _ h₃) _ z hJ, r₂, r₃] at a₃
  have a₄ := congrArg Units.val (comm _ r z J hJ)
  rw [Units.val_mul, Units.val_mul, Units.val_mul, ← gs_unit _ z ⊤ trivial] at a₄
  have a₅ : (gs (r ≫ (fst T A).left) z ⊤ (c : Γ(T.left, ⊤)) - 1) * gs (r ≫ (fst T A).left) z ⊤ u = 1 := by
    have := congrArg (gs (r ≫ (fst T A).left) z ⊤) hu
    simpa only [gs_eq (r ≫ (fst T A).left) z ⊤ trivial, map_mul, map_sub, map_one] using this
  have key : ((thetaVal θy r z J * thetaVal θ (r ≫ (translT A θy.pt).left) z J).val) * secVal s (𝟙 _) z J = 0 := by
    rw [Units.val_mul]
    linear_combination (-gs (r ≫ (fst T A).left) z ⊤ u) * (a₁ - (thetaVal θy r z J).val * a₃ + secVal s (𝟙 _) z J * a₄) -
      (thetaVal θy r z J).val * (thetaVal θ (r ≫ (translT A θy.pt).left) z J).val * secVal s (𝟙 _) z J * a₅
  exact (Units.mul_right_eq_zero _).1 key
end GlobalTheory.ThetaScalar
