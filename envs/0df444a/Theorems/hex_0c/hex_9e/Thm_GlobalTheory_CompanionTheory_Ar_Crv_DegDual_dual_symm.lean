-- Prove2me | Theorems.hex_0c.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_Crv_DegDual_dual_symm
-- name    : GlobalTheory.CompanionTheory.Ar.Crv.DegDual.dual_symm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:38:09.187061+00:00
-- url     : https://prove2.me/theorems/0c9e5cbd-3b69-57af-b0c0-4534036571f9
-- title:
--   Deg Dual: dual symm
-- statement:
--   The Deg Dual construction uses the dual symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualLatticeDegreeNeg.lean#L34-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualLatticeDegreeNeg.lean#L34-L43

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_b1.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BundleDegreeEqSumValuationsStatement
import Definitions.hex_50.hex_40.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualLatticeDegreeNeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Crv.DegDual
open GlobalTheory.CompanionTheory.Ar.Crv Module
variable {K : Type} [Field K] (C : ACurve K)
  {V V' : Type} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

theorem GlobalTheory.CompanionTheory.Ar.Crv.DegDual.dual_symm (B : V →ₗ[K] V' →ₗ[K] K) {n : ℕ}
    (b : Basis (Fin n) K V) (b' : Basis (Fin n) K V')
    (hb : ∀ y q, b'.repr y q = B (b q) y) (x : V) (q : Fin n) :
    b.repr x q = B.flip (b' q) x := by sorry
