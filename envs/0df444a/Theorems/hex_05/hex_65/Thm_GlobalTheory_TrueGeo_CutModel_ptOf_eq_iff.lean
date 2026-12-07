-- Prove2me | Theorems.hex_05.hex_65.Thm_GlobalTheory_TrueGeo_CutModel_ptOf_eq_iff
-- name    : GlobalTheory.TrueGeo.CutModel.ptOf_eq_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T18:42:16.765286+00:00
-- url     : https://prove2.me/theorems/0565eac6-2f44-5b25-872e-783f8218a440
-- title:
--   Cut Model: pt Of eq iff
-- statement:
--   The Cut Model construction uses the pt Of eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsTangentOrigin.lean#L193-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsTangentOrigin.lean#L193-L198

import Mathlib
import Definitions.hex_b3.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTangent
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_c9.hex_46.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsTangentOrigin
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

theorem GlobalTheory.TrueGeo.CutModel.ptOf_eq_iff (v v' : Fin (N + 1) → AlgebraicClosure E) (hv : v ≠ 0) (hv' : v' ≠ 0) :
    ptOf F E N v hv = ptOf F E N v' hv' ↔ ∃ u : (AlgebraicClosure E)ˣ, v' = u • v := by sorry
