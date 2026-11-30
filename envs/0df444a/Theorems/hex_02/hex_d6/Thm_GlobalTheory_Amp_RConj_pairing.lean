-- Prove2me | Theorems.hex_02.hex_d6.Thm_GlobalTheory_Amp_RConj_pairing
-- name    : GlobalTheory.Amp.RConj.pairing
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:18:15.927335+00:00
-- url     : https://prove2.me/theorems/02d6165f-6f6f-51fc-81a0-17280dbc5485
-- title:
--   RConj: pairing
-- statement:
--   The RConj construction uses the pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MapConjLebesgueCommonStabilizerNormalForm.lean#L628-L635
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MapConjLebesgueCommonStabilizerNormalForm.lean#L628-L635

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_c6.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousUpperOff
import Definitions.hex_0a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MapConjLebesgueCommonStabilizerNormalForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.RConj
open GlobalTheory.Amp.Rad GlobalTheory.Amp.USplit
variable {k r : ℕ}

theorem GlobalTheory.Amp.RConj.pairing {g : Mat k r} (hg : g ∈ GG k r) (x i : Fin (2 * r + k + 1)) :
    ∑ a, star (g (esI k r a) x) * g (eI k r a) i + ∑ n, star (g (wI k r n) x) * sg k n * g (wI k r n) i +
      ∑ a, star (g (eI k r a) x) * g (esI k r a) i = Hpk k r x i := by sorry
