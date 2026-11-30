-- Prove2me | solution 1 for GlobalTheory.JumpDictionaryFoundation.mult_eq_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:59:11.567401+00:00
-- url     : https://prove2.me/submissions/5dfe914f-8535-465e-841a-5b6c5bf96e88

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
variable (i : D.nd.Loc) (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i))
namespace GlobalTheory.JumpDictionaryFoundation
theorem _root_.solution {n : ℕ} (r : GE D.nd →* GL (Fin n) (D.nd.O i))
    (hc : Continuous fun g => ((r g : GL (Fin n) (D.nd.O i)) : Matrix (Fin n) (Fin n) (D.nd.O i)))
    (hd : Br.IsdRW D.loc D.nbr i w hw r) (τ : LocEmb D i w hw) (a : ℤ) :
    (Br.IsJumpW D.loc D.nbr i w hw r τ a ↔
      a ∈ D.naut.jumpsW i (mapRep (iotaOQ D.nd D.naut i) r) (globEmb D i w hw τ)) ∧
    Br.jumpMult D.loc D.nbr i w hw r τ a =
      ((D.naut.jumpsW i (mapRep (iotaOQ D.nd D.naut i) r) (globEmb D i w hw τ)).count a : ℤ) := by
  have h := ((D.loc_tie i w hw).2.1 n r hc).2.2.2 (globEmb D i w hw τ) τ (fun _ => rfl)
  exact ⟨(h.1 hd a).symm, (h.2 hd a).symm⟩
end GlobalTheory.JumpDictionaryFoundation
