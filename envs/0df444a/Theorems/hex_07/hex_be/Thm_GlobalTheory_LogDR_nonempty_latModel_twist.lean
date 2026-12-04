-- Prove2me | Theorems.hex_07.hex_be.Thm_GlobalTheory_LogDR_nonempty_latModel_twist
-- name    : GlobalTheory.LogDR.nonempty_latModel_twist
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:45:02.464603+00:00
-- url     : https://prove2.me/theorems/07be0603-d68f-57af-a4ce-e7e5fca8b654
-- title:
--   Log DR: nonempty lat Model twist
-- statement:
--   The Log DR construction uses the nonempty lat Model twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyLatModelTwist.lean#L149-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyLatModelTwist.lean#L149-L156

import Definitions.hex_a7.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CechFam
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_cb.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSubsingletonCohTwistTensLbPow
import Definitions.hex_e3.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyLatModelTwist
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LogDR

theorem GlobalTheory.LogDR.nonempty_latModel_twist : ∀ (X : Scheme.{0}) [IsIntegral X] {V : Type} [AddCommGroup V]
    [Module X.functionField V] (M M' : X → AddSubgroup V) (F : X.Modules) (D : CartierDiv X)
    (L : LB X) (r : L.ι → X.functionFieldˣ), Presents D L r →
    (∀ y (g : X.functionFieldˣ) (v : V), D.IsEqn y g → (v ∈ M' y ↔ (g : X.functionField) • v ∈ M y)) →
    LatModel M F → Nonempty (LatModel M' (twist F L)) := by sorry
