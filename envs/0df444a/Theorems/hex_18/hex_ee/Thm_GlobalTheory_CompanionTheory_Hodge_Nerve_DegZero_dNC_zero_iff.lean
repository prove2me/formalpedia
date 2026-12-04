-- Prove2me | Theorems.hex_18.hex_ee.Thm_GlobalTheory_CompanionTheory_Hodge_Nerve_DegZero_dNC_zero_iff
-- name    : GlobalTheory.CompanionTheory.Hodge.Nerve.DegZero.dNC_zero_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:07:54.881585+00:00
-- url     : https://prove2.me/theorems/18ee3493-73b2-5a18-80ee-bd83fdba5dd1
-- title:
--   Deg Zero: d NC zero iff
-- statement:
--   The Deg Zero construction uses the d NC zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NerveCechDegreeZeroCompatible.lean#L76-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NerveCechDegreeZeroCompatible.lean#L76-L90

import Mathlib
import Definitions.hex_d3.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CubeResApply
import Definitions.hex_f1.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NerveCechDegreeZeroCompatible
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.CompanionTheory.Hodge.Nerve
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hodge GlobalTheory.CompanionTheory.Hodge.Nerve GlobalTheory.CompanionTheory.Hodge.Nerve.DegZero
variable {R : Type} [CommRing R]
variable {P : Type} [SemilatticeInf P] {κ : Type} (e : κ → P) (G : Pᵒᵖ ⥤ ModuleCat.{0} R)

theorem GlobalTheory.CompanionTheory.Hodge.Nerve.DegZero.dNC_zero_iff (x : NC G 0) : dNC G 0 x = 0 ↔ Compat G x := by sorry
