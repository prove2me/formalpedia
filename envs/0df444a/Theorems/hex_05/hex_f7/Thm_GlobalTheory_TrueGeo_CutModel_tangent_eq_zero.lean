-- Prove2me | Theorems.hex_05.hex_f7.Thm_GlobalTheory_TrueGeo_CutModel_tangent_eq_zero
-- name    : GlobalTheory.TrueGeo.CutModel.tangent_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T18:42:02.048326+00:00
-- url     : https://prove2.me/theorems/05f7d45d-1b96-5f99-a06a-61a6ff78a64d
-- title:
--   Cut Model: tangent eq zero
-- statement:
--   The Cut Model construction uses the tangent eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsTangentOrigin.lean#L258-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsTangentOrigin.lean#L258-L284

import Mathlib
import Definitions.hex_b3.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTangent
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_c9.hex_46.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsTangentOrigin
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.ProjVar GlobalTheory.ProjSpace Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.CutModel
variable {F : Type} [Field F] [NumberField F] (Y : Var F) (E : Type) [Field E] [NumberField E] [Algebra F E] {n : ℕ}
  (w : Fin n → Y.Fn) (c : Fin Y.dim → Fin n → 𝓞 E)
variable (F) (N : ℕ)
omit [NumberField F] [NumberField E]

theorem GlobalTheory.TrueGeo.CutModel.tangent_eq_zero {F : Type} [Field F] [Algebra F E] (Y : Var F) {i : Fin (Y.N + 1)}
    (hi : Y.ι (genericPoint Y.X) ∈ chart F Y.N i) (y : GeomPt Y E) (hx : Y.ι (below y.1) ∈ chart F Y.N i)
    (u : Fin (Y.N + 1) → Y.X.presheaf.stalk (below y.1)) (hu : ∀ l, algebraMap _ Y.Fn (u l) = Y.coordFn hi l)
    (δ : Y.X.presheaf.stalk (below y.1) →+ AlgebraicClosure E) (hδ : IsTangent Y E y δ)
    (h : ∀ l, δ (u l) = 0) : δ = 0 := by sorry
