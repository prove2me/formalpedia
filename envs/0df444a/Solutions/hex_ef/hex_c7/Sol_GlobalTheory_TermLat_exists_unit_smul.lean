-- Prove2me | solution 1 for GlobalTheory.TermLat.exists_unit_smul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:18:34.514096+00:00
-- url     : https://prove2.me/submissions/ed55ede0-4e79-4ca0-8c97-8faf99297e87

import Mathlib
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_76.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalTermLatticeOverInnerDatumFgSpan
import Theorems.hex_20.hex_c9.Thm_GlobalTheory_TermLat_cj_mem
import Theorems.hex_aa.hex_0c.Thm_GlobalTheory_TermLat_exists_fin
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TermLat
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
end GlobalTheory.TermLat
end
end
section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TermLat
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
end GlobalTheory.TermLat
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TermLat
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} (Fr : FrameD H r)
theorem solution {L : Submodule M.L.O (H.Wb Fr.f)} (hL : Fr.IsInner L)
    (x : ↥(H.perp (H.X Fr.f))) : ∃ c : E, IsUnit c ∧ H.mkW Fr.f (c • x) ∈ L := by
  obtain ⟨G, hG⟩ := hL.1
  let ψ : H.Wb Fr.f →ₗ[E] E := Submodule.liftQ _ (hl H (x : V) ∘ₗ (H.perp (H.X Fr.f)).subtype) (by
    intro w hw
    simp only [Submodule.mem_comap, Submodule.subtype_apply] at hw
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, hl_apply]
    exact h_eq_zero_comm H (x.2 _ hw))
  have hψ : ∀ y : ↥(H.perp (H.X Fr.f)), ψ (H.mkW Fr.f y) = H.h y x := fun y => rfl
  obtain ⟨a, ha, hint⟩ := exists_fin M.L (G.image ψ)
  have hcF : algebraMap 𝒪[F] E a = algebraMap F E (a : F) := IsScalarTower.algebraMap_apply 𝒪[F] F E a
  have ha' : (a : F) ≠ 0 := fun h => ha (Subtype.ext h)
  have hc : IsUnit (algebraMap 𝒪[F] E a) := by rw [hcF]; exact (Ne.isUnit ha').map _
  have hcj : M.L.cj (algebraMap 𝒪[F] E a) = algebraMap 𝒪[F] E a := by rw [hcF]; exact M.L.cj.commutes _
  have key : ∀ z ∈ L, algebraMap 𝒪[F] E a * ψ z ∈ M.L.O := by
    intro z hz
    rw [← hG] at hz
    induction hz using Submodule.span_induction with
    | mem z hz => exact hint _ (Finset.mem_image_of_mem _ hz)
    | zero => simp
    | add z z' _ _ h h' => rw [map_add, mul_add]; exact M.L.O.add_mem h h'
    | smul o z _ h =>
      rw [LinearMap.map_smul_of_tower]
      show algebraMap 𝒪[F] E a * ((o : E) * ψ z) ∈ M.L.O
      rw [mul_left_comm]
      exact M.L.O.mul_mem o.2 h
  refine ⟨algebraMap 𝒪[F] E a, hc, (hL.2.1 _).2 fun y hy => ?_⟩
  show H.h (algebraMap 𝒪[F] E a • (x : V)) y ∈ M.L.O
  rw [H.h_smul_left, H.h_herm y (x : V), ← hcj, ← map_mul]
  have := key _ hy
  rw [hψ] at this
  exact cj_mem M.L this
