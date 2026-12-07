-- Prove2me | Theorems.hex_40.hex_79.Thm_GlobalTheory_TrueGeo_GenAt_unitAt
-- name    : GlobalTheory.TrueGeo.GenAt.unitAt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T18:46:26.405071+00:00
-- url     : https://prove2.me/theorems/4079b607-0465-5011-bedf-b4f702bf8f55
-- title:
--   Gen At: unit At
-- statement:
--   The Gen At construction uses the unit At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/LinearIndependentOfCutSec.lean#L190-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/LinearIndependentOfCutSec.lean#L190-L191

import Mathlib
import Definitions.hex_b3.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTangent
import Definitions.hex_eb.hex_a5.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ArakelovDegreeEqDegreeOfFamily
import Definitions.hex_ad.hex_85.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LinearIndependentOfCutSec
import Theorems.hex_22.hex_ef.Thm_GlobalTheory_Cartier_IsRatSec_unitAt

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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TopForm Formalism.BasicNotions
open scoped ComplexOrder
open GlobalTheory GlobalTheory.TrueGeo
open Res
variable {F : Type} [Field F] [NumberField F] (Y : Var F)
variable (E : Type) [Field E] [NumberField E] [Algebra F E] {n : ℕ} (w : Fin n → Y.Fn)
  (c : Fin Y.dim → Fin n → 𝓞 E)
variable {Y E w c} {x : Y.X} {y : GeomPt Y E} {k k' : Fin n} {g g' e : Y.Fnˣ} {Δ : Y.Dv} {f f' : Y.Fn}
omit [NumberField F]

theorem GlobalTheory.TrueGeo.GenAt.unitAt (h : GenAt Y w x k) (h' : GenAt Y w x k') : UnitAt x (w k / w k') := by sorry
