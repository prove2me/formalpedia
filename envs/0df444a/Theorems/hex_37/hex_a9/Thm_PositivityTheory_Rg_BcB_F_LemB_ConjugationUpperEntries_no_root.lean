-- Prove2me | Theorems.hex_37.hex_a9.Thm_PositivityTheory_Rg_BcB_F_LemB_ConjugationUpperEntries_no_root
-- name    : PositivityTheory.Rg.BcB.F.LemB.ConjugationUpperEntries.no_root
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:20:56.723097+00:00
-- url     : https://prove2.me/theorems/37a9f6f6-2ad9-544f-8b74-b4d14e9d8370
-- title:
--   Conjugation Upper Entries: no root
-- statement:
--   The Conjugation Upper Entries construction uses the no root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/BaseChangeWeyl/ContinuousRingHom.lean#L74-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/BaseChangeWeyl/ContinuousRingHom.lean#L74-L103

import Definitions.hex_fd.hex_bd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SatIndepOf
import Definitions.hex_f3.hex_71.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_BaseChangeWeyl_ContinuousRingHom
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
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

theorem PositivityTheory.Rg.BcB.F.LemB.ConjugationUpperEntries.no_root {d m : ℕ} (a : ℤ) (hda : Valued.v ((d : w.adicCompletion E)) = exp a) (ha : a < 0) (hm : -a < m)
    (x : w.adicCompletion E) (hx : 1 < Valued.v x) : ¬ ∃ y : w.adicCompletion E, y ^ m = 1 + d * x ^ m := by sorry
