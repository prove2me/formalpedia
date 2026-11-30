-- Prove2me | solution 1 for GlobalTheory.JumpDictionaryFoundation.embOver_true_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:23:45.005042+00:00
-- url     : https://prove2.me/submissions/781b2e8d-93da-404c-971b-48900ee6f061

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_04.hex_16.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_JumpDictionary
import Definitions.hex_0c.hex_6b.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_PrimeTypeRows
import Definitions.hex_0a.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BlockComplementLattice
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsNormPrimeIffInertiaDegEqOneAndFiniteRamified
import Definitions.hex_00.hex_87.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_TwistedGLEmbedding
import Definitions.hex_39.hex_f4.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DeterminantInTorus
import Definitions.hex_e2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JumpDictCrysAtOfWeights
import Theorems.hex_0a.hex_20.Thm_GlobalTheory_JumpDictionaryFoundation_embOver_false_sqrt
import Theorems.hex_60.hex_f2.Thm_GlobalTheory_JumpDictionaryFoundation_embOver_true_apply
import Theorems.hex_58.hex_35.Thm_GlobalTheory_JumpDictionaryFoundation_conj_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.IndefiniteRowSideFullHecke.JumpDictionary
open GlobalTheory GlobalTheory.JumpDictionaryFoundation
variable (D : D7)
namespace GlobalTheory.JumpDictionaryFoundation
theorem _root_.solution (ρ ρ' : D.what₂.Tau) : embOver D ρ true ≠ embOver D ρ' false := by
  intro h
  have h1 := DFunLike.congr_fun h D.host.sqrtMinusD
  rw [embOver_true_apply, embOver_false_sqrt, embOver_false_sqrt] at h1
  exact conj_ne D.host h1
end GlobalTheory.JumpDictionaryFoundation
