-- Prove2me | solution 1 for GlobalTheory.ZH.PureWt.translate_appLE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:37:59.441358+00:00
-- url     : https://prove2.me/submissions/5f1832f2-25b0-44f1-b449-f8502402f6ab

import Mathlib
import Definitions.hex_57.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HasWtZero
import Definitions.hex_d2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPartPartSec
import Definitions.hex_d3.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPointTranslatePure
import Definitions.hex_9b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CoordOfHasWeight
import Definitions.hex_b5.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HasTorusWeightIffTorusEquivariant
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_76.hex_ce.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.PureWt
variable {S : Scheme.{0}} {E : SplitExt S} {G : Over S} [GrpObj G] (D : E.GtDatum G)
namespace GlobalTheory.ZH.PureWt
theorem _root_.solution (V : E.B.left.Opens) (τ : G ⟶ splitTorus S E.X)
    (hle : D.q.left ⁻¹ᵁ V ≤ ((τ ≫ D.i) * 𝟙 G).left ⁻¹ᵁ (D.q.left ⁻¹ᵁ V))
    (s : Γ(G.left, D.q.left ⁻¹ᵁ V)) (χ : E.X) (hs : UFib.HasWt D.i _ s χ) (a : Γ(S, ⊤))
    (ha : τ.left.appTop.hom (charUnit S E.X χ).val = G.hom.appTop.hom a) :
    (((τ ≫ D.i) * 𝟙 G).left.appLE _ _ hle).hom s =
      (D.q.left.app V).hom ((E.B.hom.appLE ⊤ V le_top).hom a) * s := by
  refine fn_ext fun z hz => ?_
  have e := hs G τ (𝟙 G) z hz
  have e₁ : gs (𝟙 G.left) z _ ((((τ ≫ D.i) * 𝟙 G).left.appLE _ _ hle).hom s) =
      gs ((τ ≫ D.i) * 𝟙 G).left z _ s :=
    (gs_res (𝟙 G.left) z hle hz _).trans ((gs_pull (𝟙 G.left) ((τ ≫ D.i) * 𝟙 G).left z (D.q.left ⁻¹ᵁ V) (hle hz) s).trans (by rw [Category.id_comp]))
  have e₂ : gs (𝟙 G.left) z _ ((D.q.left.app V).hom ((E.B.hom.appLE ⊤ V le_top).hom a)) =
      gs G.hom z ⊤ a := by
    refine (gs_pull (𝟙 G.left) _ z V hz _).trans ((gs_res (𝟙 G.left ≫ D.q.left) z (U := E.B.hom ⁻¹ᵁ ⊤) le_top hz _).trans
      ((gs_pull _ E.B.hom z ⊤ trivial a).trans ?_))
    rw [Category.id_comp, Over.w]
  rw [e₁, e, gs_mul (𝟙 G.left) z (D.q.left ⁻¹ᵁ V) hz, e₂, gm_val _ _ ⊤ trivial, gs_eq _ _ ⊤ trivial]
  exact congrArg₂ (· * ·) (congrArg (G.left.presheaf.germ ⊤ z trivial).hom ha) rfl
end GlobalTheory.ZH.PureWt
