-- Prove2me | solution 1 for GlobalTheory.TypeInertia.potCrys_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:19:08.249323+00:00
-- url     : https://prove2.me/submissions/c0409a73-b645-434f-b9a9-cf25d01c7948

import Mathlib
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_71.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjPlMemPlacesOver
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysLatOfTrivial
import Definitions.hex_80.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyZeroOfDeRhamCharacter
import Theorems.hex_04.hex_ee.Thm_GlobalTheory_TypeInertia_cont_mapRep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass
open Formalism.MainNotions.PairedCharacterCondition Polynomial
open Classical
noncomputable section
open GlobalTheory GlobalTheory.TypeInertia
variable {D : D7}
namespace GlobalTheory.TypeInertia
theorem _root_.solution (h0 : SumRepresentations.tie0 D) (hPH : tiePH (D := D)) (i : D.nd.Loc)
    (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i)) {a : ℕ}
    (ρ : GE D.nd →* GL (Fin a) (D.nd.O i))
    (hc : Continuous fun g => ((ρ g : GL (Fin a) (D.nd.O i)) : Matrix (Fin a) (Fin a) (D.nd.O i)))
    (hdR : D.naut.IsdRW i (mapRep (iotaOQ D.nd D.naut i) ρ) w)
    (hm : D.naut.mono0 (D.naut.wdOf i (mapRep (iotaOQ D.nd D.naut i) ρ) w)) :
    Br.IsPotCrysW D.loc D.nbr i w hw ρ := by
  have hQ := (h0.2.2.2.1 i a _ w hw (cont_mapRep hPH i w hw ρ hc)).2 ⟨hdR, hm⟩
  exact ((hPH i w hw).2.1 a ρ hc).2.2.1.1 hQ
end GlobalTheory.TypeInertia
