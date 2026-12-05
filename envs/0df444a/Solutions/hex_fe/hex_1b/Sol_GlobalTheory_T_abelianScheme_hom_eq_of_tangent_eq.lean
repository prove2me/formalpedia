-- Prove2me | solution 1 for GlobalTheory.T.abelianScheme_hom_eq_of_tangent_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:38:03.556631+00:00
-- url     : https://prove2.me/submissions/314699b7-df33-4222-9760-98e8971a8b07

import Mathlib
import Definitions.hex_f5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeHomEqOfTangentEq
import Mathlib
import Definitions.hex_47.hex_03.Def_Formalism_LocalToGlobal_ProjectiveLattices_SatLeaves
import Definitions.hex_e4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeHomEqOfTangentEqStatement
import Theorems.hex_7a.hex_39.Thm_GlobalTheory_LieFaithful_hom_eq_of_tangent_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
theorem solution : ∀ (k : Type) [Field k] [CharZero k] (A B : Over (Sp k)) [GrpObj A] [IsCommMonObj A] [GrpObj B] [IsCommMonObj B], IsAbelianScheme A → IsAbelianScheme B → ∀ (f f' : A ⟶ B) [IsMonHom f] [IsMonHom f'], (∀ v : overAt (𝟙 (Sp k)) (DualNumber k) ⟶ A, smT (𝟙 (Sp k)) 0 v = 1 → v ≫ f = v ≫ f') → f = f' := by
  first | exact @GlobalTheory.LieFaithful.hom_eq_of_tangent_eq | exact GlobalTheory.LieFaithful.hom_eq_of_tangent_eq | (intros; apply GlobalTheory.LieFaithful.hom_eq_of_tangent_eq <;> assumption)
