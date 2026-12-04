-- Prove2me | Theorems.hex_2d.hex_76.Thm_GlobalTheory_TwistCube_cechCubeRes_naturality
-- name    : GlobalTheory.TwistCube.cechCubeRes_naturality
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:41:27.731157+00:00
-- url     : https://prove2.me/theorems/2d76e592-f716-5c7b-a45b-4caaad51d110
-- title:
--   Twist Cube: cech Cube Res naturality
-- statement:
--   The Twist Cube construction uses the cech Cube Res naturality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechTwistNonzeroLocusMaps.lean#L51-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechTwistNonzeroLocusMaps.lean#L51-L54

import Mathlib
import Definitions.hex_3c.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsPowMulPowEqOfIsZeroCechH
import Definitions.hex_d4.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsResMEqMulSecOfEqZpowSec
import Definitions.hex_4f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechTwistNonzeroLocusMaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory
set_option autoImplicit false
noncomputable section
open GlobalTheory
open GlobalTheory.TwistCube
open Twist
variable {X : Scheme.{0}} (F : X.Modules) {L : LB X}
variable {ι : Type} (U : ι → X.Opens)

theorem GlobalTheory.TwistCube.cechCubeRes_naturality {G : X.Modules} (φ : F ⟶ G) {V : X.Opens} :
    cechCubeMap ℤ ⊤ U φ ≫ cechCubeRes ℤ G (cechOpen_mono (le_top (a := V)) fun _ => le_rfl) =
      cechCubeRes ℤ F (cechOpen_mono (le_top (a := V)) fun _ => le_rfl) ≫ cechCubeMap ℤ V U φ := by sorry
