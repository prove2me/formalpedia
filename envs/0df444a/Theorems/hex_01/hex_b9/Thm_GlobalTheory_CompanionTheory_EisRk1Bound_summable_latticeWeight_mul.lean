-- Prove2me | Theorems.hex_01.hex_b9.Thm_GlobalTheory_CompanionTheory_EisRk1Bound_summable_latticeWeight_mul
-- name    : GlobalTheory.CompanionTheory.EisRk1Bound.summable_latticeWeight_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:53:32.735235+00:00
-- url     : https://prove2.me/theorems/01b9ee72-ce11-5b90-b9e3-0069013b23f6
-- title:
--   Eis Rk1 Bound: summable lattice Weight mul
-- statement:
--   The Eis Rk1 Bound construction uses the summable lattice Weight mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzBruhatUniformSummableMajorant.lean#L141-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzBruhatUniformSummableMajorant.lean#L141-L153

import Mathlib
import Definitions.hex_9c.hex_b3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_RankOneEisenstein_Theta2Integral
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_8f.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBruhatUniformSummableMajorant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisRk1Bound
open NumberField NumberField.mixedEmbedding IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical nonZeroDivisors Pointwise
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Adele2
set_option synthInstance.maxSize 1000
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.EisRk1Bound.summable_latticeWeight_mul (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    Summable fun ξ : Fin 2 → K ↦
      latticeWeight J (Module.finrank ℤ (idealLattice K J) + 1) (ξ 0) *
        latticeWeight J (Module.finrank ℤ (idealLattice K J) + 1) (ξ 1) := by sorry
