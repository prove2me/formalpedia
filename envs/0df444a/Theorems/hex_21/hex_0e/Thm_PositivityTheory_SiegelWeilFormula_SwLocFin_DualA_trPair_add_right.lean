-- Prove2me | Theorems.hex_21.hex_0e.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_trPair_add_right
-- name    : PositivityTheory.SiegelWeilFormula.SwLocFin.DualA.trPair_add_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T22:57:29.079634+00:00
-- url     : https://prove2.me/theorems/210ea612-01f2-584a-a78b-530075d0c8f2
-- title:
--   Dual A: tr Pair add right
-- statement:
--   The Dual A construction uses the tr Pair add right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalCharacterIntegrals/AnnihilatorDuality.lean#L62-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalCharacterIntegrals/AnnihilatorDuality.lean#L62-L65

import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Definitions.hex_a9.hex_c8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_AnnihilatorDuality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin PositivityTheory.SiegelWeilFormula.SwLocFin.DualA
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc Filter Topology
open scoped TensorProduct Matrix
set_option linter.unusedSectionVars false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (R : Type) [CommRing R] [Algebra F R] {n : ℕ}

theorem PositivityTheory.SiegelWeilFormula.SwLocFin.DualA.trPair_add_right (S T T' : Matrix (Fin n) (Fin n) (R ⊗[F] E)) :
    trPair R S (T + T') = trPair R S T + trPair R S T' := by sorry
