-- Prove2me | solution 2 for GlobalTheory.RootsSplitTest.zSplits_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:57:44.162701+00:00
-- url     : https://prove2.me/submissions/b63a8353-2ea2-4a8c-ac0c-2ad392986f6e

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_SplittingOfRoots
import Definitions.hex_83.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIsotropicGroupLatticeClassRepresentatives
import Definitions.hex_13.hex_08.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InZhGeoInjStable
import Definitions.hex_e9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFramedPointBaseChangeAlgHom
import Definitions.hex_d8.hex_3e.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_PowSqEqOneOfKilledBy
import Theorems.hex_51.hex_b7.Thm_GlobalTheory_RootsSplitTest_geoExhaust_of_field
import Theorems.hex_d0.hex_be.Thm_GlobalTheory_FramedBaseChange_exists_frMap
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
open GlobalTheory GlobalTheory.RootsSplitTest
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor NumberField
open Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.SplittingOfRoots
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
namespace GlobalTheory.RootsSplitTest
theorem _root_.solution (hL : Laws)
    (hs : ∀ (S : Type) [CommRing S] (x0 : Sp S ⟶ Xo.X) (n : ℕ) (Λ : GenLat E n) (N : ℕ), Λ.Unimod → Λ.LevOK N l.M →
      ∃ (B : Type) (_ : CommRing B) (φ : S →+* B)
        (z : Fin (Λ.zCard N (Dw.p + Dw.q)) → Fin n → (ptO Xo (spMap φ ≫ x0) ⟶ Xo.univ.t.G)),
        φ.FaithfullyFlat ∧ (∀ i, InZh Xo Λ N (z i)) ∧ GeoInj Xo (spMap φ ≫ x0) z)
    (hf : ∀ (n : ℕ) (Λ : GenLat E n) (N : ℕ), Λ.Unimod → Λ.LevOK N l.M → ∀ (k : Type) [Field k] (x : Sp k ⟶ Xo.X)
      (w : Fin (Λ.zCard N (Dw.p + Dw.q)) → Fin n → (ptO Xo x ⟶ Xo.univ.t.G)),
      (∀ i, InZh Xo Λ N (w i)) → GeoInj Xo x w → ∀ a, InZh Xo Λ N a → ∃ i, w i = a) : ZSplits Xo c := by
  intro n Λ N hU hLev S _ _ y
  obtain ⟨B, _, φ₁, z, hφ, hz, hg⟩ := hs S y.x n Λ N hU hLev
  let _ : Algebra c.F B := (φ₁.comp (algebraMap c.F S)).toAlgebra
  let φ : S →ₐ[c.F] B := { φ₁ with commutes' := fun _ => rfl }
  obtain ⟨y', hy'⟩ := FramedBaseChange.exists_frMap hL E H Dw l Xo c S B φ y
  have hx : y'.x = spMap φ₁ ≫ y.x := hy'.1
  have key : ∀ x : Sp B ⟶ Xo.X, x = spMap φ₁ ≫ y.x → ∃ w, IsSplitBy Xo Λ N x w := by
    rintro _ rfl
    exact ⟨z, hz, hg, geoExhaust_of_field Xo Λ N _ z (hf n Λ N hU hLev) hz hg⟩
  obtain ⟨w, hw⟩ := key _ hx
  exact ⟨B, inferInstance, inferInstance, φ, y', w, hφ, hy', hw⟩
end GlobalTheory.RootsSplitTest
