-- Prove2me | Theorems.hex_29.hex_53.Thm_GlobalTheory_T_model_inclusion_level_change
-- name    : GlobalTheory.T.model_inclusion_level_change
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:36:27.413117+00:00
-- url     : https://prove2.me/theorems/29534ad0-d157-5267-ad99-188cbbbd0ef7
-- title:
--   T: model inclusion level change
-- statement:
--   The T construction uses the model inclusion level change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ModelInclusionLevelChangeStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ModelInclusionLevelChangeStatement.lean#L11-L12

import Mathlib
import Definitions.hex_57.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ModelInclusionLevelChange
import Mathlib
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_f1.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ModelInclusionLevelChangeStatement
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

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

theorem GlobalTheory.T.model_inclusion_level_change : Out.Laws → Out.Laws2 → Out.Laws3 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (Xo : ∀ l : Level H, Moduli D l) (n N : ℕ) (T : Top Xo n N), ToroidalLevelCompatibility (H := H) (D := D) → ∀ (l₀ l : Level H) (B : BaseModel T l₀) (c : Coeff l) (R : Type) [CommRing R] (ω : R →+* c.F) (bR : RZ H (n * l₀.M) 1 →+* R), 0 < n → l₀.Dvd l → IsDedFrac ω → IsInc (RZ H (n * l₀.M) 1).subtype (c.F.val.toRingHom.comp ω) bR → ∃ (C : Model (Xo l) c ω) (k : KA l₀ →+* c.F) (r : (Xo l).XF c ⟶ (Xo l₀).X) (ν : SABMap C.oF.t (Xo l₀).univ.t r), r ≫ (Xo l₀).s = pullback.snd _ _ ≫ spMap k ∧ IsInc (KA l₀).val.toRingHom c.F.val.toRingHom k ∧ LevComp C.oF (Xo l₀).univ r ν ∧ Nonempty ((ofModel C).Above B.C bR r ν) := by sorry
