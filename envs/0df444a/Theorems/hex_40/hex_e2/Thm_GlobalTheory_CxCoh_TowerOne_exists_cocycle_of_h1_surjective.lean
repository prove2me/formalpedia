-- Prove2me | Theorems.hex_40.hex_e2.Thm_GlobalTheory_CxCoh_TowerOne_exists_cocycle_of_h1_surjective
-- name    : GlobalTheory.CxCoh.TowerOne.exists_cocycle_of_h1_surjective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:40:19.842748+00:00
-- url     : https://prove2.me/theorems/40e2e7cd-d71b-596c-a1c9-830e8d4a53fd
-- title:
--   Tower One: exists cocycle of h1 surjective
-- statement:
--   The Tower One construction uses the exists cocycle of h1 surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/H1BijectiveOfExhaustingFiltration.lean#L32-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/H1BijectiveOfExhaustingFiltration.lean#L32-L41

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_1b.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TowerComplexLiftAndExtensionLemmasStatement
import Definitions.hex_e9.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_H1BijectiveOfExhaustingFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory GlobalTheory.CxCoh
open GlobalTheory GlobalTheory.CxCoh GlobalTheory.CxCoh.TowerOne
universe u u'
variable {C : Type u} [Category.{0} C] {C' : Type u'} [Category.{0} C'] {K : Cx C} {K' : Cx C'}

theorem GlobalTheory.CxCoh.TowerOne.exists_cocycle_of_h1_surjective (m : CxMap K K') (hm : Function.Surjective m.h1) (z' : K'.T1)
    (hz : z' ∈ K'.Z1) : ∃ z ∈ K.Z1, ∃ g, z' = m.p1 z + K'.D0 g := by sorry
