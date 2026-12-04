-- Prove2me | Theorems.hex_3e.hex_10.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_ShNu_nM_transpose
-- name    : PositivityTheory.SiegelWeilFormula.SwLocFin.ShNu.nM_transpose
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:00:34.044971+00:00
-- url     : https://prove2.me/theorems/3e10eaf2-b106-5b15-91d3-6e198179aa8c
-- title:
--   Sh Nu: n M transpose
-- statement:
--   The Sh Nu construction uses the n M transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalCharacterIntegrals/ShellNu.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalCharacterIntegrals/ShellNu.lean#L36-L40

import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Definitions.hex_a7.hex_ee.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellNu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open PositivityTheory.SiegelWeilFormula.SwLocFin.ShNu
variable {v : HeightOneSpectrum (𝓞 F)} {n : ℕ}

theorem PositivityTheory.SiegelWeilFormula.SwLocFin.ShNu.nM_transpose (x : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) : nM v xᵀ = nM v x := by sorry
