-- Prove2me | Theorems.hex_05.hex_ef.Thm_GlobalTheory_CompanionTheory_StdChart_sub_unitary
-- name    : GlobalTheory.CompanionTheory.StdChart.sub_unitary
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T12:50:23.05356+00:00
-- url     : https://prove2.me/theorems/05ef35e4-628e-5aa1-989f-e2847f6e3644
-- title:
--   Std Chart: sub unitary
-- statement:
--   The Std Chart construction uses the sub unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemUpperHalf.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemUpperHalf.lean#L30-L35

import Mathlib
import Definitions.hex_74.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_EisensteinChartSplitting_TChartSplit
import Definitions.hex_e9.hex_db.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FrameConj
import Definitions.hex_1c.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousRxSymm
import Definitions.hex_d9.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemUpperHalf
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal Matrix TensorProduct
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open PositivityTheory.RgEis ResidueKilled.Tr
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.StdChart
variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ}

theorem GlobalTheory.CompanionTheory.StdChart.sub_unitary (M : Matrix (Fin (n + n)) (Fin (n + n)) ℂ) :
    M ∈ Matrix.unitaryGroup (Fin (n + n)) ℂ ↔
      M.submatrix finSumFinEquiv finSumFinEquiv ∈ Matrix.unitaryGroup (Fin n ⊕ Fin n) ℂ := by sorry
