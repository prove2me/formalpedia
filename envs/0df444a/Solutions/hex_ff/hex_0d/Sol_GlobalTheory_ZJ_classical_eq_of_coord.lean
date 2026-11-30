-- Prove2me | solution 1 for GlobalTheory.ZJ.classical_eq_of_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:00:32.930489+00:00
-- url     : https://prove2.me/submissions/b4fbe3b5-8a7d-433b-9356-c34742715142

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_e9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KbIsAlgClosedAndConj
import Definitions.hex_85.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AlgHomEqOfReductionEqOfCoordsEq
import Definitions.hex_e2.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClassicalPointEqOfReductionCoords
import Theorems.hex_a1.hex_6e.Thm_GlobalTheory_ZJ_section_eq_of_coord
import Theorems.hex_a0.hex_6e.Thm_GlobalTheory_ZJ_kb_isAlgClosed_and_conj
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
noncomputable section
open GlobalTheory GlobalTheory.ZJ
namespace GlobalTheory.ZJ
theorem _root_.solution : ∀ C : Core, C.HasTests → C.Fib → ∀ (w : C.G.toScheme) (W : C.G.toScheme.Opens) (hw : w ∈ W) (u : Fin C.g → Γ(C.G.toScheme, W)), C.Coord w W hw u → ∀ (p : ℕ) [Fact p.Prime] (a a' : Sp (OO p) ⟶ W.toScheme), C.Cl (a ≫ W.ι ≫ C.GG.hom) → a ≫ W.ι ≫ C.GG.hom = a' ≫ W.ι ≫ C.GG.hom → a (cPt p) = ⟨w, hw⟩ → rPt p ≫ a = rPt p ≫ a' → (∀ i, a.appTop.hom (W.topIso.inv.hom (u i)) = a'.appTop.hom (W.topIso.inv.hom (u i))) → a = a' := by
  intro C hT _ w W hw u hC p _ a a' hcl hy hx hr hu
  obtain ⟨τ⟩ := hT p _ hcl
  obtain ⟨c, hc1, hc2⟩ := τ.lift (a ≫ W.ι) (Category.assoc _ _ _)
  obtain ⟨c', hc1', hc2'⟩ := τ.lift (a' ≫ W.ι) ((Category.assoc _ _ _).trans hy.symm)
  have := τ.smooth
  have : Smooth τ.H.hom := SmoothOfRelativeDimension.smooth C.g _
  have hfac := τ.fac
  have hfo := τ.f_over
  have himm := τ.imm
  have key := section_eq_of_coord C.GG.hom W w hw u hC (GlobalTheory.ZJ.kb_isAlgClosed_and_conj p).2.1
    (pullback.snd τ.H.hom (spMap τ.j)) (pullback.fst _ _ ≫ τ.f) (a ≫ W.ι ≫ C.GG.hom)
    (by rw [Category.assoc, hfo, pullback.condition_assoc, hfac]) ?_
    (pullback.lift c (𝟙 _) (by simp [hc1])) (pullback.lift c' (𝟙 _) (by simp [hc1']))
    (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _) a a'
    (by rw [pullback.lift_fst_assoc, hc2]) (by rw [pullback.lift_fst_assoc, hc2'])
    ((Scheme.Hom.comp_apply _ _ _).trans (congrArg Subtype.val hx)) hr
    (fun i => congrArg (Scheme.ΓSpecIso (.of (OO p))).hom.hom (hu i))
  · have : c = c' := by simpa only [pullback.lift_fst] using congr($key ≫ pullback.fst _ _)
    rw [← cancel_mono W.ι, ← hc2, ← hc2', this]
  · intro T α β r hα hβ hF
    let h : pullback τ.H.hom (rPt p ≫ spMap τ.j) ⟶ pullback C.GG.hom (rPt p ≫ a ≫ W.ι ≫ C.GG.hom) :=
      pullback.lift (pullback.fst _ _ ≫ τ.f) (pullback.snd _ _) (by
        rw [Category.assoc, hfo, pullback.condition_assoc, Category.assoc, hfac])
    have h1 : h ≫ pullback.fst _ _ = pullback.fst _ _ ≫ τ.f := pullback.lift_fst _ _ _
    have h2 : h ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
    have := himm h h1 h2
    have e : pullback.lift (f := τ.H.hom) (g := rPt p ≫ spMap τ.j) (α ≫ pullback.fst _ _) r
          (by rw [Category.assoc, pullback.condition, reassoc_of% hα]) =
        pullback.lift (β ≫ pullback.fst _ _) r
          (by rw [Category.assoc, pullback.condition, reassoc_of% hβ]) := by
      rw [← cancel_mono h]
      apply pullback.hom_ext
      · simp only [Category.assoc, h1, pullback.lift_fst_assoc, hF]
      · simp only [Category.assoc, h2, pullback.lift_snd]
    apply pullback.hom_ext
    · simpa only [pullback.lift_fst] using congr($e ≫ pullback.fst _ _)
    · rw [hα, hβ]
end GlobalTheory.ZJ
