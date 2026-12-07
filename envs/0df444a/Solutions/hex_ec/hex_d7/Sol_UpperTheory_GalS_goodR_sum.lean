-- Prove2me | solution 1 for UpperTheory.GalS.goodR_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:16:01.829575+00:00
-- url     : https://prove2.me/submissions/ee98003b-340e-4b8f-bcae-23a8bea4871b

import Definitions.hex_ca.hex_ed.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_TrivialLocalCondition
import Definitions.hex_23.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisRepBaseChange
import Definitions.hex_2e.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisRepTwist
import Definitions.hex_61.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisRepWeilJumps
import Definitions.hex_34.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisRepMultisetJumps
import Definitions.hex_8a.hex_5b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_GoodRCongr
import Theorems.hex_7b.hex_6f.Thm_UpperTheory_GalS_ind_unique
import Theorems.hex_ed.hex_94.Thm_GlobalTheory_BCGal_AwayRep_sum
import Theorems.hex_9d.hex_47.Thm_GlobalTheory_BCGal_cont_sumRep
import Theorems.hex_ee.hex_2e.Thm_GlobalTheory_BCGal_ss_sumRep
import Theorems.hex_f6.hex_a6.Thm_GlobalTheory_Proof_SemisimpleRepresentationIntegralConjugate_Realised_sum
import Theorems.hex_db.hex_4f.Thm_UpperTheory_GalN_RelA_sum
import Theorems.hex_74.hex_24.Thm_UpperTheory_GalN_RelW_sum
import Theorems.hex_7c.hex_6b.Thm_UpperTheory_GalS_RelW_sum
import Theorems.hex_3b.hex_0e.Thm_UpperTheory_GalS_nc_sum
import Theorems.hex_07.hex_94.Thm_UpperTheory_Lit_Car_RelA_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.GalIsoBC GlobalTheory.HalfTwist
open UpperTheory UpperTheory.GalS
open UpperTheory.GalN (RelA)
namespace UpperTheory.GalS
theorem _root_.solution {D : D7} (h0 : SumRepresentations.tie0 D) {i : D.nd.Loc} {a b : ℕ} {p q : ∀ w, D.naut.LP w}
    {m m' : (D.host.E →+* ℂ) → Multiset ℂ} (ha : GoodR' D i a p m) (hb : GoodR' D i b q m') :
    GoodR' D i (a + b) (fun w => D.naut.lpSum (p w) (q w)) (fun τ => m τ + m' τ) := by
  obtain ⟨ρ, c, s, o, u⟩ := ha
  obtain ⟨ρ', c', s', o', u'⟩ := hb
  obtain ⟨k1, k2, k3⟩ := (h0.2.2.2.2.2 i).2.2.1 a b ρ ρ' c c'
  refine ⟨SumRepresentations.At.sumRep ρ ρ', GlobalTheory.BCGal.cont_sumRep ρ ρ' c c', GlobalTheory.BCGal.ss_sumRep ρ ρ' s s', fun w hw => ?_,
    fun w hw hn => ?_⟩
  · rw [k2 w (Or.inl hw) (Or.inl hw)]; exact (o w hw).sum h0.1 (o' w hw)
  · obtain ⟨n1, n2⟩ := nc_sum h0.1 _ _ hn
    obtain ⟨d, r, j⟩ := u w hw n1
    obtain ⟨d', r', j'⟩ := u' w hw n2
    refine ⟨(k1 w hw).2 ⟨d, d'⟩, by rw [k2 w (Or.inr d) (Or.inr d')]; exact r.sum h0.1 r', fun τ hτ => ?_⟩
    rw [k3 τ (fun w' h' => by rw [ind_unique hτ h']; exact ⟨d, d'⟩), Multiset.map_add, j τ hτ, j' τ hτ]
end UpperTheory.GalS
