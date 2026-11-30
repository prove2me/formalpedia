-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.TrivialOfDensityOneCharacters.valueOneAt_of_trivAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:08:10.926417+00:00
-- url     : https://prove2.me/submissions/37673b1a-3fc9-4a11-9ea3-c221a1f2082d

import Mathlib
import Definitions.hex_c5.hex_78.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DegOneIffSurjective
import Definitions.hex_92.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CountableIdealSummableAbsNormRpow
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TrivialOfDensityOne
import Theorems.hex_e3.hex_8e.Thm_GlobalTheory_HeckeSplit_TrivAt_unrAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TrivialOfDensityOneCharacters
open NumberField IsDedekindDomain HeckeValGen GlobalTheory.HeckeSplit
variable {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.IndefiniteRowSideFullHecke.TrivialOfDensityOneCharacters
theorem _root_.solution {χ : Ideles L →* ℂˣ} {P : HeightOneSpectrum (𝓞 L)} (h : TrivAt χ P) :
    ValueOneAt χ P := ⟨h.unrAt, fun ϖ _ => h ϖ⟩
end GlobalTheory.IndefiniteRowSideFullHecke.TrivialOfDensityOneCharacters
