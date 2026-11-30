-- Prove2me | Theorems.hex_44.hex_fc.Thm_RootFieldNumerics_TF_jPos
-- name    : RootFieldNumerics.TF.jPos
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:17:13.461585+00:00
-- url     : https://prove2.me/theorems/44fc305b-520d-5195-8439-82172144ef72
-- title:
--   TF: j Pos
-- statement:
--   The TF construction uses the j Pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/TestPolynomialShiftValues.lean#L17-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/TestPolynomialShiftValues.lean#L17-L105

import Mathlib
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_ca.hex_fb.Def_Formalism_LocalToGlobal_LatticeGeometry_PluckerHadamard_WeylPolynomialAlgebra
import Definitions.hex_91.hex_4a.Def_Development_WeilBound_CoreStatements_FlagImmersions_TestPolynomialShiftValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics RootFieldNumerics.TF
open Finset MvPolynomial Formalism.L2.Geo Formalism.L2.Geo.WeylPolynomialAlgebra

theorem RootFieldNumerics.TF.jPos (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (hj : j ≤ N) :
    0 < (-1) ^ (idxS Ψ N j).card * PhiL j (a0n Ψ N j) (∏ t ∈ idxS Ψ N j, ell t) := by sorry
