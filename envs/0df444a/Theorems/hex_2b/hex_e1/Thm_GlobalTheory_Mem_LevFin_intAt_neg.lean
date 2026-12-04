-- Prove2me | Theorems.hex_2b.hex_e1.Thm_GlobalTheory_Mem_LevFin_intAt_neg
-- name    : GlobalTheory.Mem.LevFin.intAt_neg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:52:14.140915+00:00
-- url     : https://prove2.me/theorems/2be1b767-5282-5761-bf08-2e676e60fa1f
-- title:
--   Lev Fin: int At neg
-- statement:
--   The Lev Fin construction uses the int At neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevQFiniteIndexAndRoot.lean#L36-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevQFiniteIndexAndRoot.lean#L36-L37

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
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)}

theorem GlobalTheory.Mem.LevFin.intAt_neg {a : E} (ha : IntAt P a) : IntAt P (-a) := by sorry
