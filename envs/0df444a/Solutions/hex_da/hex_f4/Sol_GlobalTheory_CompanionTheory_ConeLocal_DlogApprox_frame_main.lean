-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeLocal.DlogApprox.frame_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:47:12.677314+00:00
-- url     : https://prove2.me/submissions/70cf2b04-dff7-4d77-87f4-4db3399f5162

import Mathlib
import Definitions.hex_c5.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocDefs
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_6e.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClassIndependent
import Definitions.hex_7b.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFrameTaylorClassEq
import Theorems.hex_29.hex_bc.Thm_GlobalTheory_CompanionTheory_ConeLocal_DlogApprox_frame_core
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_Cris_Thick_Hom_mem
import Theorems.hex_0a.hex_bb.Thm_GlobalTheory_DeRham_IsLieImage_sub_mem
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb GlobalTheory.CompanionTheory.ConeLocal
open GlobalTheory.CatH (face toLast)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeLocal GlobalTheory.CompanionTheory.ConeLocal.DlogApprox
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C}
namespace GlobalTheory.CompanionTheory.ConeLocal.DlogApprox
theorem _root_.solution {Fil : ℤ → IdF Φ.A} (hF : IsFil Φ Fil) {d : ℕ} (E : Frame Φ d) (hc : E.GrConst Fil)
    (p : Fin d → Φ.A.obj E.D → Φ.A.obj E.D) (ht : Taylor Fil E p) (σ : ∀ T : C, E.D ⟶ T)
    (G : Φ.A.obj E.D) (hG : IsUnit G) (gh : ∀ T, Φ.A.obj T)
    (hg : ∀ T, gh T - (Φ.A.map (σ T)).hom G ∈ Φ.J.S T)
    (hun : ∀ T, ∀ x ∈ Φ.J.S T, IsUnit (1 + x)) :
    (∀ T, gh T * Ring.inverse ((Φ.A.map (σ T)).hom G) - 1 ∈ Φ.J.S T) ∧
    ∀ {T T' : C} (φ : T ⟶ T'),
      (gh T' * Ring.inverse ((Φ.A.map φ).hom (gh T)) - 1 ∈ Φ.J.S T') ∧
      gh T' * Ring.inverse ((Φ.A.map φ).hom (gh T)) - 1 -
        (∑ i, E.a σ i φ * (Φ.A.map (σ T')).hom (Ring.inverse G * p i G) +
          ((gh T' * Ring.inverse ((Φ.A.map (σ T')).hom G) - 1) -
            (Φ.A.map φ).hom (gh T * Ring.inverse ((Φ.A.map (σ T)).hom G) - 1))) ∈ (Fil 2).S T' := by
  have hy : ∀ T, IsUnit ((Φ.A.map (σ T)).hom G) := fun T => hG.map (Φ.A.map (σ T)).hom
  have hyi : ∀ T, (Φ.A.map (σ T)).hom G * Ring.inverse ((Φ.A.map (σ T)).hom G) = 1 :=
    fun T => Ring.mul_inverse_cancel _ (hy T)
  have hh : ∀ T, gh T * Ring.inverse ((Φ.A.map (σ T)).hom G) - 1 ∈ Φ.J.S T := by
    intro T
    have e : gh T * Ring.inverse ((Φ.A.map (σ T)).hom G) - 1 =
        (gh T - (Φ.A.map (σ T)).hom G) * Ring.inverse ((Φ.A.map (σ T)).hom G) := by
      linear_combination hyi T
    rw [e]
    exact (Φ.J.S T).mul_mem_right _ (hg T)
  refine ⟨hh, ?_⟩
  intro T T' φ
  set H := gh T' * Ring.inverse ((Φ.A.map (σ T')).hom G) - 1 with hHd
  set h0 := gh T * Ring.inverse ((Φ.A.map (σ T)).hom G) - 1 with hh0
  set H0 := (Φ.A.map φ).hom h0 with hH0d
  have hHm : H ∈ Φ.J.S T' := hh T'
  have hH0m : H0 ∈ Φ.J.S T' := Φ.J.map_mem φ (hh T)
  have e1 : gh T = (1 + h0) * (Φ.A.map (σ T)).hom G := by
    rw [hh0]; linear_combination (-gh T) * hyi T
  have e2 : gh T' = (1 + H) * (Φ.A.map (σ T')).hom G := by
    rw [hHd]; linear_combination (-gh T') * hyi T'
  have hU : IsUnit (gh T) := by
    rw [e1]; exact (hun T _ (hh T)).mul (hy T)
  have e3 : (Φ.A.map φ).hom (gh T) = (1 + H0) * (Φ.A.map (σ T ≫ φ)).hom G := by
    rw [e1, map_mul, map_add, map_one, Φ.A.map_comp]
    rfl
  have hW : Ring.inverse ((Φ.A.map φ).hom (gh T)) * ((1 + H0) * (Φ.A.map (σ T ≫ φ)).hom G) = 1 := by
    rw [← e3]
    exact Ring.inverse_mul_cancel _ (hU.map (Φ.A.map φ).hom)
  have key := frame_core hF E hc p ht σ G hG φ hHm hH0m hW
  rw [← e2] at key
  refine ⟨?_, key⟩
  have hle : (Fil 2).S T' ≤ Φ.J.S T' := by
    rw [← hF.one]; exact hF.anti (by norm_num) T'
  have hs : ∑ i, E.a σ i φ * (Φ.A.map (σ T')).hom (Ring.inverse G * p i G) + (H - H0) ∈ Φ.J.S T' :=
    (Φ.J.S T').add_mem ((Φ.J.S T').sum_mem fun i _ => (Φ.J.S T').mul_mem_right
      ((Φ.A.map (σ T')).hom (Ring.inverse G * p i G)) (E.mem i (σ T ≫ φ) (σ T'))) ((Φ.J.S T').sub_mem hHm hH0m)
  have h6 := (Φ.J.S T').add_mem (hle key) hs
  rw [sub_add_cancel] at h6
  exact h6
end GlobalTheory.CompanionTheory.ConeLocal.DlogApprox
