-- Prove2me | Theorems.hex_2b.hex_60.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_LatticeCovolumeGrowth_digits_sep
-- name    : PositivityTheory.SiegelWeilFormula.SwLocFin.LatticeCovolumeGrowth.digits_sep
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:28:48.618473+00:00
-- url     : https://prove2.me/theorems/2b60d562-875e-5a91-95d2-a89c6c82febf
-- title:
--   Lattice Covolume Growth: digits sep
-- statement:
--   The Lattice Covolume Growth construction uses the digits sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalCharacterIntegrals/ExistsLatticeNormGePow.lean#L33-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalCharacterIntegrals/ExistsLatticeNormGePow.lean#L33-L56

import Definitions.hex_6a.hex_c3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ContinuousLatticeNorm
import Definitions.hex_6a.hex_ad.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ExistsLatticeNormGePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin PositivityTheory.SiegelWeilFormula.SwLocFin.LatticeCovolumeGrowth
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open PositivityTheory.SiegelWeilFormula.SwLocFin
open scoped TensorProduct Matrix ENNReal NNReal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {v : HeightOneSpectrum (𝓞 F)}

theorem PositivityTheory.SiegelWeilFormula.SwLocFin.LatticeCovolumeGrowth.digits_sep {ϖ : Fv F v} (hϖ1 : ‖ϖ‖ < 1) :
    ∀ (m : ℕ) (δ δ' : Fin m → Bool), δ ≠ δ' → ‖ϖ‖ ^ m ≤ ‖digits ϖ m δ - digits ϖ m δ'‖
  := by sorry
