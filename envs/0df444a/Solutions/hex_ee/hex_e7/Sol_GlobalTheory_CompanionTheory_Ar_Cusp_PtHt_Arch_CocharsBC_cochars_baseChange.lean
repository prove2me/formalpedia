-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.Arch.CocharsBC.cochars_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:42:38.024263+00:00
-- url     : https://prove2.me/submissions/7915d6de-e50a-4515-87f6-96cc71dff090

import Mathlib
import Definitions.hex_42.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusOver
import Definitions.hex_fa.hex_fc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLieLieModel
import Definitions.hex_22.hex_84.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusOverLieModelBaseChange
import Theorems.hex_8e.hex_b0.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PtHt_Arch_CocharsBC_pt_ext
import Theorems.hex_bb.hex_82.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PtHt_Arch_CocharsBC_isTanAt_comp
import Theorems.hex_4d.hex_50.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PtHt_Arch_CocharsBC_push_eq
import Theorems.hex_98.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_TorusModel_isCocharLie_lieModel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PtHt GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.Arch GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.Arch.CocharsBC
open GlobalTheory.CompanionTheory.Ar.TorusModel
namespace GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.Arch.CocharsBC
theorem _root_.solution : ∀ (L L' : Type) [Field L] [Field L'] (e : L →+* L') (G : Over (Sp L)) (G' : Over (Sp L')) [GrpObj G] [GrpObj G'] (φ : G'.left ⟶ G.left) (τ : TorusExtension G) (τ' : TorusExtension G'), IsGrpPullback G' G (spMap e) φ → GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.Arch.TorusOver e τ τ' φ → ∀ (V V' : Type) [AddCommGroup V] [Module L V] [AddCommGroup V'] [Module L' V'] (MV : LieModel G (𝟙 (Sp L)) V) (MV' : LieModel G' (𝟙 (Sp L')) V') (j : V →+ V'), (∀ x, (MV'.pt (j x)).left ≫ φ = spMap (dualMap e) ≫ (MV.pt x).left) → ∀ I : AddSubgroup V, (letI := τ.addCommGroup; ∃ MT : LieModel (splitTorus (Sp L) τ.X) (𝟙 _) (τ.X →+ L), IsCocharLie MT ∧ ∀ x, x ∈ I ↔ ∃ δ : τ.X →+ ℤ, MV.pt x = MT.pt ((Int.castAddHom L).comp δ) ≫ τ.i) → (letI := τ'.addCommGroup; ∃ MT : LieModel (splitTorus (Sp L') τ'.X) (𝟙 _) (τ'.X →+ L'), IsCocharLie MT ∧ ∀ x, x ∈ I.map j ↔ ∃ δ : τ'.X →+ ℤ, MV'.pt x = MT.pt ((Int.castAddHom L').comp δ) ≫ τ'.i) := by
  intro L L' _ _ e G G' _ _ φ τ τ' hP hTO V V' _ _ _ _ MV MV' j hj I hI
  letI := τ.addCommGroup
  letI := τ'.addCommGroup
  obtain ⟨κ, hκ⟩ := hTO
  obtain ⟨MT, hMT, hI⟩ := hI
  have hM' := isCocharLie_lieModel (X := τ'.X) (𝟙 (Sp L'))
  have hi := τ.i_hom
  have hp := fun δ => push_eq e φ τ.i τ'.i κ hκ MT hMT (lieModel (𝟙 (Sp L'))) hM' δ
  have hfw : ∀ (x : V) (δ : τ.X →+ ℤ), MV.pt x = MT.pt ((Int.castAddHom L).comp δ) ≫ τ.i →
      MV'.pt (j x) = (lieModel (𝟙 (Sp L'))).pt ((Int.castAddHom L').comp (δ.comp κ.symm.toAddMonoidHom)) ≫ τ'.i := by
    intro x δ hx
    refine pt_ext e hP _ _ ?_
    rw [hj x, hx, hp δ]
  refine ⟨lieModel (𝟙 (Sp L')), hM', fun x' => ⟨?_, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨δ, hδ⟩ := (hI x).1 hx
    exact ⟨_, hfw x δ hδ⟩
  · rintro ⟨δ', hδ'⟩
    set δ : τ.X →+ ℤ := δ'.comp κ.toAddMonoidHom with hδ
    obtain ⟨x, hx⟩ := MV.onto _ (isTanAt_comp τ.i _ _ (MT.tan ((Int.castAddHom L).comp δ)))
    refine ⟨x, (hI x).2 ⟨δ, hx⟩, MV'.inj ?_⟩
    rw [hfw x δ hx, hδ', hδ]
    congr 3
    ext χ
    simp
end GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.Arch.CocharsBC
