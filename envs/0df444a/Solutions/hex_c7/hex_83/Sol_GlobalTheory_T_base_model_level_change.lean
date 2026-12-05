-- Prove2me | solution 1 for GlobalTheory.T.base_model_level_change
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:25:33.72963+00:00
-- url     : https://prove2.me/submissions/336abbe6-26bc-4fcb-9216-40bd6a81222b

import Mathlib
import Definitions.hex_5b.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseModelLevelChange
import Mathlib
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_e4.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseModelLevelChangeStatement
import Theorems.hex_23.hex_b0.Thm_GlobalTheory_Models_Domination_dominates_of_above

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
set_option maxHeartbeats 1000000
theorem solution : Out.Laws → Out.Laws2 → Out.Laws3 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (Xo : ∀ l : Level H, Moduli D l) (n N : ℕ) (T : Top Xo n N) (l₀ l : Level H) (B : BaseModel T l₀) (c : Coeff l) (R O' : Type) [CommRing R] [CommRing O'] (ω : R →+* c.F) (β' : O' →+* c.F) (bR : RZ H (n * l₀.M) 1 →+* R) (C : Model (Xo l) c ω) (Y' : Model (Xo l) c β') (b' : R →+* O') (k : KA l₀ →+* c.F) (r : (Xo l).XF c ⟶ (Xo l₀).X) (ν : SABMap C.oF.t (Xo l₀).univ.t r), r ≫ (Xo l₀).s = pullback.snd _ _ ≫ spMap k → IsInc (KA l₀).val.toRingHom c.F.val.toRingHom k → LevComp C.oF (Xo l₀).univ r ν → (ofModel C).Above B.C bR r ν → IsDedFrac ω → IsDedFrac β' → β'.comp b' = ω → Raises B Y' → Dominates C Y' b' := by
  first | exact @GlobalTheory.Models.Domination.dominates_of_above | exact GlobalTheory.Models.Domination.dominates_of_above | (intros; apply GlobalTheory.Models.Domination.dominates_of_above <;> assumption)
