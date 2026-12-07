-- Prove2me | Theorems.hex_32.hex_cf.Thm_GlobalTheory_SmallInduced_exists_small_of_smallSec
-- name    : GlobalTheory.SmallInduced.exists_small_of_smallSec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T18:48:19.750692+00:00
-- url     : https://prove2.me/theorems/32cf5066-22d5-58bb-acfb-24f27f6b44bc
-- title:
--   Small Induced: exists small of small Sec
-- statement:
--   The Small Induced construction uses the exists small of small Sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSmallOfSmallSec.lean#L60-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSmallOfSmallSec.lean#L60-L112

import Mathlib
import Definitions.hex_b3.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTangent
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_48.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuativeExtensionPointStatement
import Definitions.hex_51.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSmallOfSmallSec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.CechPic GlobalTheory.Cartier.CartierDiv
set_option autoImplicit false
open GlobalTheory GlobalTheory.SmallInduced

theorem GlobalTheory.SmallInduced.exists_small_of_smallSec : ∀ (F : Type) [Field F] [NumberField F] (C : CxSt F) (Y : Var F) (A : Adl C Y) (M : TrueGeo.Model Y) (L : HermLB M.p), A.n = 1 → A.ci = 0 → A.Induced M L 1 0 → ∀ s ∈ L.smallSec, ∃ f ∈ A.small 1, ∀ x : Y.X, A.D.GeneratesAt x f ↔ M.j x ∈ ReciprocityTheory.ChartRestriction.G.Out.nonzeroLocus s := by sorry
