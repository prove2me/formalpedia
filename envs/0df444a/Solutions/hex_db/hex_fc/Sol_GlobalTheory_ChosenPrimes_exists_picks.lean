-- Prove2me | solution 1 for GlobalTheory.ChosenPrimes.exists_picks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:53:05.243516+00:00
-- url     : https://prove2.me/submissions/ed8bf17a-e2a1-483b-b15c-758b7c72a4cb

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_1b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DenseFrobeniusSplitPlaces
import Definitions.hex_52.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinitePlacesInertiaNotFixingFiniteExtension
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsNormPrimeIffInertiaDegEqOneAndFiniteRamified
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAuxiliaryPrimesPrescribedFrobenius
import Theorems.hex_d7.hex_cb.Thm_GlobalTheory_ChosenPrimes_exists_seq
import Theorems.hex_8c.hex_f8.Thm_GlobalTheory_ChosenPrimes_exists_pick
import Theorems.hex_5a.hex_ec.Thm_GlobalTheory_TwistDet_over_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel
open GlobalTheory.TwistDet
open scoped Pointwise
open GlobalTheory GlobalTheory.ChosenPrimes
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
namespace GlobalTheory.ChosenPrimes
theorem _root_.solution (hC : Cheb) {V : Subgroup (GE N)} (hV : IsOpen (V : Set (GE N))) (hN : V.Normal) {R : ℕ}
    (g : Fin R → GE N) {T : Set (PlE D.host)} (hT : T.Finite) :
    ∃ P : Fin R → PlE D.host, (∀ a, Pick N V (g a) T (P a)) ∧ ∀ a b, Over (P a) (P b) → a = b := by
  refine exists_seq (fun P v => Over P v) (fun a b h => GlobalTheory.TwistDet.over_symm h) R
    (fun a x => Pick N V (g a) T x) ?_
  intro a T' hT'

  obtain ⟨x, hx1, hx2⟩ := exists_pick hC hV hN (g a) (hT.union hT')
  exact ⟨x, ⟨fun w hw => ⟨fun hwT => (hx1 w hw).1 (Or.inl hwT), (hx1 w hw).2⟩, hx2⟩,
    fun y hy hyT' => (hx1 y hy).1 (Or.inr hyT')⟩
end GlobalTheory.ChosenPrimes
