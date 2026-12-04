-- Prove2me | solution 1 for CompanionTheory.Exh.interleave_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:38:30.575363+00:00
-- url     : https://prove2.me/submissions/e794ac7b-8447-4084-aa45-4d9eb28e3963

import Definitions.hex_78.hex_e9.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_JuxtDefs
import Definitions.hex_ff.hex_6d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetMultiplicityPosImports
import Definitions.hex_65.hex_81.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_WordOccursOfSubquotientImports
import Definitions.hex_ba.hex_51.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ShuffleOfPermImports
import Definitions.hex_43.hex_41.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_JuxtShl
import Theorems.hex_57.hex_ed.Thm_CompanionTheory_Exh_interleave_nil_left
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
open CompanionTheory CompanionTheory.Exh
variable {T : Type*}
namespace CompanionTheory.Exh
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
end CompanionTheory.Exh
