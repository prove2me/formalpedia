-- Prove2me | Theorems.hex_14.hex_ad.Thm_GlobalTheory_T_exists_lattice_model
-- name    : GlobalTheory.T.exists_lattice_model
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:51:09.471056+00:00
-- url     : https://prove2.me/theorems/14adce80-4002-5b2f-8bb1-59f157a5b5cc
-- title:
--   T: exists lattice model
-- statement:
--   The T construction uses the exists lattice model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/NadelVanishingPairs/NadelVanishingLemmas/ExistsLatticeModel.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/NadelVanishingPairs/NadelVanishingLemmas/ExistsLatticeModel.lean#L11-L12

import Mathlib
import Definitions.hex_a7.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CechFam
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_cb.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSubsingletonCohTwistTensLbPow
import Definitions.hex_7b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeModel
import Definitions.hex_f5.hex_fb.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_ExistsLatticeModel
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.LogDR

theorem GlobalTheory.T.exists_lattice_model : ∀ (X : Scheme.{0}) [IsIntegral X] {V : Type} [AddCommGroup V] [Module X.functionField V] (M : X → AddSubgroup V), (∀ y (f : X.functionField) (v : V), RegAt y f → v ∈ M y → f • v ∈ M y) → ∃ F : X.Modules, Nonempty (LatModel M F) := by sorry
