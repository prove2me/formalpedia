-- Prove2me | Theorems.hex_15.hex_67.Thm_GlobalTheory_LowFilt_mem_perp
-- name    : GlobalTheory.LowFilt.mem_perp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T23:50:45.754395+00:00
-- url     : https://prove2.me/theorems/156752b2-7ca6-50e3-89ee-4cdb80ff9d09
-- title:
--   Low Filt: mem perp
-- statement:
--   The Low Filt construction uses the mem perp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmHostUnitAddConjEqOne.lean#L43-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmHostUnitAddConjEqOne.lean#L43-L43

import Mathlib
import Definitions.hex_dd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltGraded
import Definitions.hex_f8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormallyUnramifiedEtaleCompletion
import Definitions.hex_59.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHostUnitAddConjEqOne
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.LowFilt
open GlobalTheory.LowDat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {X : Type} [AddCommGroup X] [Module (𝓞 E) X]

theorem GlobalTheory.LowFilt.mem_perp {D : Datum H} {Z : Submodule (𝓞 E) D.La} {a : D.La} : a ∈ perp D Z ↔ ∀ z ∈ Z, D.EF a z = 0 := by sorry
