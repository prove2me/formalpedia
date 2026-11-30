-- Prove2me | solution 1 for GlobalTheory.Amp.StabHaar.leb_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:05:42.88736+00:00
-- url     : https://prove2.me/submissions/a7e7bda7-feeb-4a64-bc01-ac27f95fe175

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_57.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerSetEqRangeNormalFormStatement
import Definitions.hex_76.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerHaarUnimodularNormalStatement
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_f3.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerDilationWeightsDualIsotropicVector
import Theorems.hex_af.hex_09.Thm_GlobalTheory_Amp_StabHaar_block_of_subset
import Theorems.hex_b8.hex_d7.Thm_GlobalTheory_Amp_StabHaar_lebesgueWeight_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp Filter Topology
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.StabHaar
variable {k r : ℕ}
namespace GlobalTheory.Amp.StabHaar
theorem _root_.solution (j : ℕ) {β β' : Fin r → ℕ} (h : Set.range (rEl k r j β) = Set.range (rEl k r j β')) :
    lebR0 k r j β = lebR0 k r j β' := by
  have e : (fun p : UT r => β p.1.1 = β p.1.2) = (fun p : UT r => β' p.1.1 = β' p.1.2) := by
    funext p
    exact propext ⟨block_of_subset j h.le p, block_of_subset j h.ge p⟩
  show lebP k r j (fun p : UT r => β p.1.1 = β p.1.2) = lebP k r j (fun p : UT r => β' p.1.1 = β' p.1.2)
  exact lebesgueWeight_congr j _ _ e
end GlobalTheory.Amp.StabHaar
