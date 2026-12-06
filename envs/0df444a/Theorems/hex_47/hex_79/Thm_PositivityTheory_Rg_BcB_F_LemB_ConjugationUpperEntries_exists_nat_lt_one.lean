-- Prove2me | Theorems.hex_47.hex_79.Thm_PositivityTheory_Rg_BcB_F_LemB_ConjugationUpperEntries_exists_nat_lt_one
-- name    : PositivityTheory.Rg.BcB.F.LemB.ConjugationUpperEntries.exists_nat_lt_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:22:11.111786+00:00
-- url     : https://prove2.me/theorems/4779bc25-4e43-57d6-94c7-00a7dbf9fceb
-- title:
--   Conjugation Upper Entries: exists nat lt one
-- statement:
--   The Conjugation Upper Entries construction uses the exists nat lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/BaseChangeWeyl/ContinuousRingHom.lean#L21-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/BaseChangeWeyl/ContinuousRingHom.lean#L21-L29

import Definitions.hex_fd.hex_bd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SatIndepOf
import Definitions.hex_f3.hex_71.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_BaseChangeWeyl_ContinuousRingHom
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Topology WithZero
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.LemB
open PositivityTheory.Rg.BcB.F.LemB.ConjugationUpperEntries
variable {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E))

theorem PositivityTheory.Rg.BcB.F.LemB.ConjugationUpperEntries.exists_nat_lt_one : ∃ d : ℕ, 0 < d ∧ Valued.v ((d : w.adicCompletion E)) < 1 := by sorry
