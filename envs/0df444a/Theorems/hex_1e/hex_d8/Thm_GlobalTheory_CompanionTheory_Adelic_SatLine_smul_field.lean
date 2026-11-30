-- Prove2me | Theorems.hex_1e.hex_d8.Thm_GlobalTheory_CompanionTheory_Adelic_SatLine_smul_field
-- name    : GlobalTheory.CompanionTheory.Adelic.SatLine.smul_field
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:21:39.536905+00:00
-- url     : https://prove2.me/theorems/1ed8c12b-886c-487f-9840-615d1e96c99f
-- title:
--   Sat Line: smul field
-- statement:
--   The Sat Line construction uses the smul field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/IdealLineLatticeIndex.lean#L15-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/IdealLineLatticeIndex.lean#L15-L15

import Mathlib
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_b7.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIdealIndexPlaces
import Definitions.hex_bd.hex_7c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchwartzBilinear_IntegerSmulEqAlgebraMapSmul
import Definitions.hex_a1.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_IdealLineLatticeIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GroundTheory.Heights₂.Heights
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Adelic GlobalTheory.CompanionTheory.Adelic.SatLine
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem GlobalTheory.CompanionTheory.Adelic.SatLine.smul_field (c : 𝓞 K) (y : K) : c • y = (c : K) * y := by sorry
