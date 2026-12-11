-- Prove2me | Theorems.hex_1f.hex_04.Thm_GlobalTheory_CompanionTheory_StdChart_level_iff
-- name    : GlobalTheory.CompanionTheory.StdChart.level_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T12:55:31.364246+00:00
-- url     : https://prove2.me/theorems/1f045ee5-0e79-583b-a4b9-ca4252f3dcac
-- title:
--   Std Chart: level iff
-- statement:
--   The Std Chart construction uses the level iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemUpperHalf.lean#L117-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemUpperHalf.lean#L117-L126

import Mathlib
import Definitions.hex_74.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_EisensteinChartSplitting_TChartSplit
import Definitions.hex_e9.hex_db.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FrameConj
import Definitions.hex_1c.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousRxSymm
import Definitions.hex_d9.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemUpperHalf
import Theorems.hex_83.hex_f5.Thm_GlobalTheory_ThetaObjCompare_level_iff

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

theorem GlobalTheory.CompanionTheory.StdChart.level_iff (hD : Dict) (hI : DictInf) {σ : E →ₐ[F] E} (hCM : IsCMExt F E σ) (χ : (AF F ⊗[F] E)ˣ →* Circle) {N : ℕ}
    (J : Matrix (Fin N) (Fin N) E) (g : GAd σ J) :
    g ∈ levelAll σ J (stdLattice E N) 1 ↔ matHom _ σ J g ∈ (adCM σ χ).kGL (Fin N) := by sorry
