-- Prove2me | Theorems.hex_1d.hex_5f.Thm_GlobalTheory_MemLoc_thetaP_facts
-- name    : GlobalTheory.MemLoc.thetaP_facts
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T08:05:10.958624+00:00
-- url     : https://prove2.me/theorems/1d5fd9da-e8ad-5d79-9396-ec3cfe686923
-- title:
--   Mem Loc: theta P facts
-- statement:
--   The Mem Loc construction uses the theta P facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PadicIntHomUnique.lean#L60-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PadicIntHomUnique.lean#L60-L108

import Mathlib
import Definitions.hex_a1.hex_09.Def_ReciprocityTheory_DualLattices_AinfFacts
import Definitions.hex_24.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsLogAExtends
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_dc.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PadicIntHomUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc

theorem GlobalTheory.MemLoc.thetaP_facts : ∀ (l : ℕ) [Fact l.Prime], Function.Surjective (Per.θP l) ∧ RingHom.ker (Per.θP l) = Per.kerP l ∧ (∀ a : Per.Ainf l, Per.θP l (algebraMap (Per.Ainf l) (Per.AinfP l) a) = (Per.θ l a : ℂ_[l])) ∧ (∀ a : Per.AinfP l, Per.θD l (algebraMap (Per.AinfP l) (Per.BdRp l) a) = Per.θP l a) ∧ IsDomain (Per.AinfP l) ∧ Function.Injective (algebraMap (Per.Ainf l) (Per.AinfP l)) ∧ ∀ e : Per.Fl l, IsEps e → Per.kerP l = Ideal.span {algebraMap (Per.Ainf l) (Per.AinfP l) (xi e)} := by sorry
