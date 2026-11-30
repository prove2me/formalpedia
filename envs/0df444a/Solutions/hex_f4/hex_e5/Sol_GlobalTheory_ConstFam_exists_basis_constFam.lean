-- Prove2me | solution 1 for GlobalTheory.ConstFam.exists_basis_constFam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:41:27.649787+00:00
-- url     : https://prove2.me/submissions/7c454d6b-a150-40c8-a602-5eb97b6b32aa

import Mathlib
import Definitions.hex_9c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtSecIsMul
import Definitions.hex_bf.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtSub
import Definitions.hex_e4.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsFETranslateFeTranslate
import Definitions.hex_91.hex_86.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsBasisOfIsExtension
import Theorems.hex_52.hex_04.Thm_GlobalTheory_ConstFam_exists_basis_of_isExtension
import Theorems.hex_e5.hex_9a.Thm_GlobalTheory_ConstFam_exists_basis_of_components
import Theorems.hex_0c.hex_fd.Thm_GlobalTheory_ConstFam_finite_of_reps
import Theorems.hex_48.hex_11.Thm_GlobalTheory_ConstFam_IsFETranslate_unique
import Theorems.hex_07.hex_e2.Thm_GlobalTheory_ConstFam_SecThrough_unique
import Theorems.hex_70.hex_89.Thm_GlobalTheory_ConstFam_constFam_off
import Theorems.hex_16.hex_ae.Thm_GlobalTheory_ConstFam_constFam_self
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_ConstFam_isExtension_pullF
import Theorems.hex_57.hex_7c.Thm_GlobalTheory_FamFree_eq_of_eq_add_nsmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
  TopologicalSpace NumberField
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ConstFam
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.FieldBaseChange
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {c : Coeff l}
  {O : Type} [CommRing O] {β : O →+* c.F} {k : Type} [Field k] {b : O →+* k} {a : ArcIn D l β k b}
  {P : DegData (PowerSeries k) (Ideal.span {PowerSeries.X})} [Module (𝓞 E) P.toPre.X]
  {oP : letI := H.starRing; P.toPre.OAct (𝓞 E)} {φ : P.toPre.P.A.left ⟶ a.D₀.P.A.left}
  {he : eSec P.toPre.P.A ≫ φ = spMap (PowerSeries.C (R := k)) ≫ eSec a.D₀.P.A}
  {w : LB.Iso P.toPre.P.L (a.D₀.P.L.pull φ)} {e : a.D₀.X ≃ₗ[𝓞 E] P.toPre.X} (hW : WitData a P oP φ he w e)
  (F : Type) [Field F] [Algebra (FractionRing (PowerSeries k)) F] (hG : GlobalFnsSt) {j : ℕ} (hj : 1 ≤ j)
namespace GlobalTheory.ConstFam
theorem _root_.solution {C : Type} (rep : C → a.D₀.X) (hrep : ∀ α, ∃! x, ∃ mu, rep x + j • mu = α)
    {Idx : C → Type} (bas : ∀ x, Module.Basis (Idx x) k (SecBMod a.D₀ j (rep x))) :
    ∃ B : Module.Basis (Σ x, Idx x) F (Fam P.toPre F j),
      ∀ x i, B ⟨x, i⟩ = constFam hW F hG hj (rep x) (bas x i) := by
  let _ : Algebra k F := (constF k F).toAlgebra
  have := finite_of_reps hj rep hrep
  choose bs hbs using fun x => exists_basis_of_isExtension (isExtension_pullF hW F j (rep x)) (bas x)
  refine exists_basis_of_components (fun x => famComp P.toPre F j (e (rep x))) (fun m hm => ?_) bs _
    (fun x i => (constFam_self hW F hG hj _ _).trans (hbs x i).symm) (fun x y i h => ?_)
  · refine fam_ext fun χ i => ?_
    obtain ⟨x, ⟨mu, hmu⟩, -⟩ := hrep (e.symm χ)
    have hχ : ∃ nu, e (rep x) + j • nu = χ :=
      ⟨e mu, by rw [← map_nsmul, ← map_add, hmu, LinearEquiv.apply_symm_apply]⟩
    exact congrArg (fun q => LB.Sec.f q i) (FamFree.eq_of_eq_add_nsmul hG m 0 hχ (hm x))
  · refine constFam_off hW F hG hj _ _ _ fun mu hmu => h ?_
    refine (hrep (rep y)).unique ⟨0, by rw [smul_zero, add_zero]⟩ ⟨e.symm mu, e.injective ?_⟩
    rw [map_add, map_nsmul, LinearEquiv.apply_symm_apply, hmu]
end GlobalTheory.ConstFam
