-- Prove2me | Theorems.hex_1f.hex_eb.Thm_GlobalTheory_Mem_LevFin_qOf_ne
-- name    : GlobalTheory.Mem.LevFin.qOf_ne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:53:11.217326+00:00
-- url     : https://prove2.me/theorems/1feb0011-b85b-5900-8ce4-41f6b1676e14
-- title:
--   Lev Fin: q Of ne
-- statement:
--   The Lev Fin construction uses the q Of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevQFiniteIndexAndRoot.lean#L134-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevQFiniteIndexAndRoot.lean#L134-L135

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_0a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReduction
import Definitions.hex_f7.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntAtNatCast
import Definitions.hex_b2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevQFiniteIndexAndRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.CongLevel GlobalTheory.GO.ChRoot
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LevFin

theorem GlobalTheory.Mem.LevFin.qOf_ne {X : Fields} (P : HeightOneSpectrum (𝓞 X.E)) : ((qOf P : ℕ) : X.E) ≠ 0 := by sorry
