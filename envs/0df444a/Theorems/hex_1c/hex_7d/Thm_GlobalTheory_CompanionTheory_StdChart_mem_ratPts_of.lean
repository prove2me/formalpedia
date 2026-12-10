-- Prove2me | Theorems.hex_1c.hex_7d.Thm_GlobalTheory_CompanionTheory_StdChart_mem_ratPts_of
-- name    : GlobalTheory.CompanionTheory.StdChart.mem_ratPts_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T12:48:42.00191+00:00
-- url     : https://prove2.me/theorems/1c7d8565-b1fa-515d-9b46-66300eaaada3
-- title:
--   Std Chart: mem rat Pts of
-- statement:
--   The Std Chart construction uses the mem rat Pts of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemUpperHalf.lean#L128-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemUpperHalf.lean#L128-L143

import Mathlib
import Definitions.hex_74.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_EisensteinChartSplitting_TChartSplit
import Definitions.hex_e9.hex_db.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FrameConj
import Definitions.hex_1c.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousRxSymm
import Definitions.hex_d9.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemUpperHalf
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.StdChart.mem_ratPts_of (σ : E →ₐ[F] E) {N : ℕ} (J : Matrix (Fin N) (Fin N) E) (g : GAd σ J) (γ : GL (Fin N) E)
    (e : Formalism.UG.bc (inclR (F := F) (E := E) (AF F)) γ = matHom _ σ J g) : g ∈ ratPts σ J := by sorry
