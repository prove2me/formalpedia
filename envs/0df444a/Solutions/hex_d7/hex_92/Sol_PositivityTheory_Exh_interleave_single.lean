-- Prove2me | solution 1 for PositivityTheory.Exh.interleave_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T20:21:03.141606+00:00
-- url     : https://prove2.me/submissions/5af46338-23b8-4ad8-93d8-edcbe3f11352

import Definitions.hex_cc.hex_07.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_JuxtDefs
import Definitions.hex_5c.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityPosStatement
import Definitions.hex_25.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WordOccursOfSubquotientStatement
import Definitions.hex_ee.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShuffleOfPermStatement
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_ae.hex_85.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_JuxtShl
import Theorems.hex_4c.hex_cf.Thm_PositivityTheory_Exh_interleave_nil_left
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M
open PositivityTheory PositivityTheory.Exh
variable {T : Type*}
namespace PositivityTheory.Exh
theorem _root_.solution {a : T} {v w : List T} (h : Zc.Comb.Interleave [a] v w) :
    ∃ P Q : List T, v = P ++ Q ∧ w = P ++ a :: Q := by
  generalize hu : [a] = u at h
  induction h with
  | nil => cases hu
  | @left a' u v w h _ =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hu
    exact ⟨[], v, rfl, by rw [interleave_nil_left h]; rfl⟩
  | @right a' u v w _ ih =>
    obtain ⟨P, Q, rfl, rfl⟩ := ih hu
    exact ⟨a' :: P, Q, rfl, rfl⟩
end PositivityTheory.Exh
