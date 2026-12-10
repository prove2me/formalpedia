-- Prove2me | Theorems.hex_41.hex_5a.Thm_GlobalTheory_FinSepChar_mem_ann
-- name    : GlobalTheory.FinSepChar.mem_ann
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T06:41:00.121156+00:00
-- url     : https://prove2.me/theorems/415a5e45-1a2c-5460-aa36-ede19acc5f45
-- title:
--   Fin Sep Char: mem ann
-- statement:
--   The Fin Sep Char construction uses the mem ann property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompactOpenSeparating.lean#L34-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompactOpenSeparating.lean#L34-L35

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_97.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactAnnihilatorOpenSubgroupFiniteAdeles
import Definitions.hex_fc.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactOpenSeparating
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct Topology
open GlobalTheory GlobalTheory.FinSepChar
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.FinSepChar.mem_ann {ψ : AddChar (AF F) ℂ} {κ : Type} [Fintype κ] {L : AddSubgroup (κ → FiniteAdeleRing (𝓞 F) F)}
    {x : κ → FiniteAdeleRing (𝓞 F) F} : x ∈ ann ψ κ L ↔ ∀ y ∈ L, ψ (pairA F 0 (x ⬝ᵥ y)) = 1 := by sorry
