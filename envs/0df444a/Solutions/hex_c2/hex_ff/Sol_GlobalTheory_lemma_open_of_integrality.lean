-- Prove2me | solution 1 for GlobalTheory.lemma_open_of_integrality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:09:43.274138+00:00
-- url     : https://prove2.me/submissions/4b676adf-35c5-46e4-9988-0951439f4405

import Mathlib
import Definitions.hex_66.hex_07.Def_Formalism_SharpRestriction_LevelLetterCocycles_TypePrimeCongruences
import Definitions.hex_05.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_CongruenceAnnihilatesCharacterPart
import Definitions.hex_82.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionEveryLocalisation
import Definitions.hex_bb.hex_c5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_GaloisConditionFiveExtraOf
import Definitions.hex_fc.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LemmaOpenOfIntegrality
import Theorems.hex_a4.hex_a1.Thm_Formalism_MainNotions_LargeLevelLemmas_eigenspace_lemma_clause
import Theorems.hex_68.hex_7d.Thm_Formalism_MainNotions_LargeLevelLemmas_relation_lemma_clause
import Theorems.hex_c7.hex_40.Thm_Formalism_MainNotions_LargeLevelLemmas_span_lemma_clause
import Theorems.hex_3b.hex_77.Thm_Formalism_MainNotions_N_galois_condition_one_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (D : D7) (h41 : Formalism.MainNotions.SumRepresentations.Conclusion41 D) : TypePrimeCongruences.CongruenceModules.SupplierRemainingLemmas D :=
  fun i _ _ _ r ρ hr =>
    ⟨LargeLevelLemmas.span_lemma_clause i r (galois_condition_one_of D i r h41 hr),
      fun π _ _ => ⟨LargeLevelLemmas.eigenspace_lemma_clause i r ρ π, LargeLevelLemmas.relation_lemma_clause i r ρ π⟩⟩
end GlobalTheory
