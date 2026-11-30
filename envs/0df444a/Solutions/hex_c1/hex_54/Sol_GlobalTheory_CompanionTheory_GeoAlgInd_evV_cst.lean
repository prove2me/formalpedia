-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GeoAlgInd.evV_cst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:08:39.102102+00:00
-- url     : https://prove2.me/submissions/fed44c79-29e5-4025-add2-cdf469e2aea4

import Mathlib
import Definitions.hex_a3.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeoDefs
import Definitions.hex_0d.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemHomogeneousIdealOfEvalZero
import Definitions.hex_12.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraicallyIndependentCoords
import Theorems.hex_7b.hex_db.Thm_GlobalTheory_CompanionTheory_GeoAlgInd_awayToSection_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison.Pb
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GeoAlgInd
open MvPolynomial
namespace GlobalTheory.CompanionTheory.GeoAlgInd
theorem _root_.solution {K : Type} [Field K] {X : Scheme.{0}} {N : ℕ} (i : X ⟶ PSpace K N)
    (q : X ⟶ Spec (CommRingCat.of K)) (hq : i ≫ PSpace.str K N = q) {g : MvPolynomial (Fin (N + 1)) K} {m : ℕ}
    (hg : g ∈ grK K N m) (V : X.Opens) (h : V ≤ i ⁻¹ᵁ Proj.basicOpen (grK K N) g) (a : K) :
    evV i g V h (cst g a) = strV q V a := by
  subst hq
  simp only [evV, cst, RingHom.comp_apply]
  rw [awayToSection_zero _ hg]
  have e1 : (i ≫ PSpace.str K N).appLE ⊤ V le_top =
      (spMap (algebraMap K (grK K N 0))).appTop ≫ (Proj.toSpecZero (grK K N)).appTop ≫ i.appLE ⊤ V le_top := by
    rw [PSpace.str, ← Scheme.Hom.comp_appTop_assoc]
    exact (Scheme.Hom.appLE_comp_appLE i _ ⊤ ⊤ V (by simp) le_top).symm
  have e2 : (Proj (grK K N)).presheaf.map (homOfLE (le_top : Proj.basicOpen (grK K N) g ≤ ⊤)).op ≫
      i.appLE _ V h = i.appLE ⊤ V le_top := Scheme.Hom.map_appLE _ _ _
  have key : CommRingCat.ofHom (algebraMap K (grK K N 0)) ≫ (Scheme.ΓSpecIso _).inv ≫
      (Proj.toSpecZero (grK K N)).appTop ≫ (Proj (grK K N)).presheaf.map (homOfLE le_top).op ≫ i.appLE _ V h =
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (i ≫ PSpace.str K N).appLE ⊤ V le_top := by
    rw [e2, e1, ← Category.assoc, ← Category.assoc (Scheme.ΓSpecIso _).inv, Scheme.ΓSpecIso_inv_naturality]
  exact congrArg (fun φ => φ.hom a) key
end GlobalTheory.CompanionTheory.GeoAlgInd
