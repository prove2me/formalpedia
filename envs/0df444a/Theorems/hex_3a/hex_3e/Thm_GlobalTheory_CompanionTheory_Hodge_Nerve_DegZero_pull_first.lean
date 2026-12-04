-- Prove2me | Theorems.hex_3a.hex_3e.Thm_GlobalTheory_CompanionTheory_Hodge_Nerve_DegZero_pull_first
-- name    : GlobalTheory.CompanionTheory.Hodge.Nerve.DegZero.pull_first
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:54:39.146373+00:00
-- url     : https://prove2.me/theorems/3a3e3928-d3ef-5300-a485-e27ac3a6b40f
-- title:
--   Deg Zero: pull first
-- statement:
--   The Deg Zero construction uses the pull first property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NerveCechDegreeZeroCompatible.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NerveCechDegreeZeroCompatible.lean#L43-L47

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
variable {C : Type} [Category.{0} C]

theorem GlobalTheory.CompanionTheory.Hodge.Nerve.DegZero.pull_first (G : C ⥤ ModuleCat.{0} R) (x : NC G 0) (c : Fin (0 + 1 + 1) ⥤ C) :
    pullNC G (Fin.succAboveOrderEmb (1 : Fin (0 + 2))).toOrderHom x c =
      (G.map (c.map (homOfLE (Fin.le_last 0)))).hom (x (pt (c.obj 0))) := by sorry
