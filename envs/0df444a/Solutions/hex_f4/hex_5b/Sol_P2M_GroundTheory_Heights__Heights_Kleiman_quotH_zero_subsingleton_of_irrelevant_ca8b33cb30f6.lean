-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_quotH_zero_subsingleton_of_irrelevant_ca8b33cb30f6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:44:56.092584+00:00
-- url     : https://prove2.me/submissions/4dbb5c3d-83ed-4795-9c40-f9fcfdf2aba9

import Mathlib
import Definitions.hex_63.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SectionCountDropFiltFiniteSt
import Definitions.hex_30.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CechH0SectionsHypothesesLine
import Definitions.hex_ae.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPrimeFiltrationPoint
import Definitions.hex_f6.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPrimeFiltrationRestrict
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_7b.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionCountDropFiltFinite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u w
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman
theorem _root_.solution (F : SubSystem S x Ω) (pp : Ideal (Poly S N))
    (hpp : ∀ i, (X i : Poly S N) ∈ pp) :
    Subsingleton (SubSystem.quotH F (F.twist (idealSys x pp)) 0) := by
  have hsub : ∀ I : Chart x,
      Subsingleton (F.sub I ⧸ SubSystem.quotSub F (F.twist (idealSys x pp)) I) := by
    intro I
    obtain ⟨i, hi⟩ := I.2.1
    have hxi : x i ≠ 0 := (mem_support x).mp (I.2.2 hi)
    refine ⟨fun a b => ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [Submodule.Quotient.eq]
    change ((a - b : F.sub I) : Ω) ∈ (F.twist (idealSys x pp)).sub I
    rw [SubSystem.twist_sub_eq_mul_of_line]
    have h1 : (1 : Ω) ∈ (idealSys x pp).sub I :=
      Submodule.subset_span ⟨X i, X i, 1, hpp i, X_mem_monos hi, isHomogeneous_X _ _,
        isHomogeneous_X _ _, by rw [aeval_X, div_self hxi]⟩
    simpa using Submodule.mul_mem_mul h1 (a - b).2
  have hC : Subsingleton (Cech.Cochain (fun I : Chart x =>
      F.sub I ⧸ SubSystem.quotSub F (F.twist (idealSys x pp)) I) 0) := by
    unfold Cech.Cochain
    exact ⟨fun a b => funext fun I => (hsub I.1).elim _ _⟩
  unfold SubSystem.quotH Cech.H
  infer_instance
end GroundTheory.Heights₂.Heights.Kleiman
