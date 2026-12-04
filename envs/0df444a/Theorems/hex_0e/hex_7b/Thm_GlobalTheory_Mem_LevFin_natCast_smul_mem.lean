-- Prove2me | Theorems.hex_0e.hex_7b.Thm_GlobalTheory_Mem_LevFin_natCast_smul_mem
-- name    : GlobalTheory.Mem.LevFin.natCast_smul_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:52:42.844788+00:00
-- url     : https://prove2.me/theorems/0e7bf0b9-cd5f-5e69-ac7a-c11b2ea9baa3
-- title:
--   Lev Fin: nat Cast smul mem
-- statement:
--   The Lev Fin construction uses the nat Cast smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevQFiniteIndexAndRoot.lean#L98-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevQFiniteIndexAndRoot.lean#L98-L100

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
variable [StarRing E]
omit [StarRing E]

theorem GlobalTheory.Mem.LevFin.natCast_smul_mem {N : ℕ} (L : Submodule (𝓞 E) (Sp E N)) (c : ℕ) {x : Sp E N} (hx : x ∈ L) : (c : E) • x ∈ L := by sorry
