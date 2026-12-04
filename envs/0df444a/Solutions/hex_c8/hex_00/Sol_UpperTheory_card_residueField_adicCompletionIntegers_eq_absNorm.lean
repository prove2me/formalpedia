-- Prove2me | solution 1 for UpperTheory.card_residueField_adicCompletionIntegers_eq_absNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:05:33.047544+00:00
-- url     : https://prove2.me/submissions/210ec10f-daac-4a22-a584-2a0d032d7a31

import Definitions.hex_72.hex_39.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_RecTTransport
import Definitions.hex_9a.hex_6c.Def_Development_DiscreteGroups_GlobalIrreducibility_DzApprox
import Definitions.hex_11.hex_61.Def_Development_AutomorphicArithmetic_WhittakerHecke_CardResidueFieldAdicCompletionIntegersEqAbsNorm
import Theorems.hex_c5.hex_9a.Thm_DiscreteGroups_sglob_DzType_exists_int_approx_compl
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq
namespace UpperTheory
theorem _root_.solution :
    ∀ {L : Type} [Field L] [NumberField L] (u : HeightOneSpectrum (𝓞 L)),
        Nat.card (IsLocalRing.ResidueField (u.adicCompletionIntegers L)) = normV u := by
  intro L _ _ u
  have hmax : ∀ a : u.adicCompletionIntegers L, a ∈ IsLocalRing.maximalIdeal (u.adicCompletionIntegers L) ↔ Valued.v (a : u.adicCompletion L) < 1 := by
    intro a
    unfold HeightOneSpectrum.adicCompletionIntegers at a ⊢
    exact Valuation.mem_maximalIdeal_iff _ _
  have hval : ∀ x : 𝓞 L, Valued.v ((algebraMap (𝓞 L) (u.adicCompletionIntegers L) x : u.adicCompletionIntegers L) : u.adicCompletion L) < 1 ↔ x ∈ u.asIdeal := by
    intro x
    rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := L)]
    rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation]
    rfl
  let ψ : 𝓞 L →+* IsLocalRing.ResidueField (u.adicCompletionIntegers L) :=
    (IsLocalRing.residue _).comp (algebraMap (𝓞 L) (u.adicCompletionIntegers L))
  have hker : RingHom.ker ψ = u.asIdeal := by
    ext x
    rw [RingHom.mem_ker]
    show IsLocalRing.residue _ _ = 0 ↔ _
    rw [IsLocalRing.residue_eq_zero_iff, hmax, hval]
  have hsurj : Function.Surjective ψ := by
    intro r
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
    have ha : Valued.v (a : u.adicCompletion L) ≤ 1 := (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).mp a.2
    obtain ⟨x, hx⟩ := DiscreteGroups.sglob.DzType.exists_int_approx_compl u _ ha
    refine ⟨x, ?_⟩
    show IsLocalRing.residue _ _ = _
    rw [eq_comm, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, hmax]
    exact hx
  show Nat.card _ = Nat.card (𝓞 L ⧸ u.asIdeal)
  exact (Nat.card_congr ((Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)).toEquiv).symm
end UpperTheory
