-- Prove2me | solution 1 for GlobalTheory.SelTwistLe.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:08:51.331481+00:00
-- url     : https://prove2.me/submissions/f26d6424-d492-4481-a8cb-efdbf0b326b3

import Mathlib
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_c8.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsUnitReprOne
import Definitions.hex_a4.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationLtOneIff
import Definitions.hex_7d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalCoefficientChangeCompare
import Definitions.hex_5a.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthQuotientMaximalIdealPowSmulTop
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NlenLeLenN
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Theorems.hex_c4.hex_76.Thm_GlobalTheory_BlochKatoBaseChangeLe_mem_HfD_iff
import Theorems.hex_af.hex_2f.Thm_GlobalTheory_BlochKatoBaseChangeLe_phi_mem_of_mem_bkG
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.WeaklyAdmissibleFiltrations Module
noncomputable section
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.WeaklyAdmissibleFiltrations Module
namespace Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace Br
section Gen
variable {l : ℕ} [Fact l.Prime] {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
  {Gw : Subgroup (Ω ≃ₐ[E] Ω)} {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  (Bw : LocBridge l E Ω Gw O)
variable [IsDomain O]
private theorem portHelper7b29d4a49709 (c : O) :
    toLLK Bw (algebraMap O (FractionRing O) c) = algebraMap (Ow Bw) (LLw Bw) (Bw.eO c) := IsFractionRing.lift_algebraMap _ _
end Gen
end Br
end Formalism.MainNotions.N
end
end
end
end


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.PtCore
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeConditions GlobalTheory.SelBaseChange GlobalTheory.BlochKatoBaseChangeLe
open scoped ENNReal
open GlobalTheory GlobalTheory.SelTwistLe
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
  {Gw : Subgroup (Ω ≃ₐ[E] Ω)}
  {O : Type} [CommRing O] [IsDomain O] [Algebra ℤ_[l] O] [TopologicalSpace O] (B : LocBridge l E Ω Gw O)
set_option synthInstance.maxHeartbeats 400000

theorem solution {k : ℕ} (M : ↥Gw →* Matrix (Fin k) (Fin k) O) (hM : ∀ a b, Continuous fun g => M g a b)
    (c : ↥(Z1 (WKG M))) (hc : Submodule.Quotient.mk c ∈ Br.bkG B P (WKG M) M) :
    ∃ z ∈ finiteCocycles (P.PD B.Kw) (matRep (Br.locM B M)), ∃ y : ↥Gw → Fin k → FractionRing O,
      (∀ g a, Br.toLLK B (y g a) = z (B.e g) a) ∧ ∀ g, c.1 g = Submodule.Quotient.mk (y g) := by
  obtain ⟨z, hz, m, h⟩ := (mem_HfD_iff P B M _).1 (phi_mem_of_mem_bkG P B M c hc)
  have hcob : cob (matRep (Br.locM B M)) m ∈ finiteCocycles (P.PD B.Kw) (matRep (Br.locM B M)) := by
    refine ⟨⟨?_, fun g h => ?_⟩, m ⊗ₜ 1, fun g => ?_⟩
    · refine continuous_pi fun a => ?_
      change Continuous fun g => (∑ j, ((B.eO (M (B.e.symm g) a j) : Br.Ow B) : Br.LLw B) * m j) - m a
      refine Continuous.sub (continuous_finset_sum _ fun j _ => Continuous.mul ?_ continuous_const)
        continuous_const
      exact continuous_subtype_val.comp (B.eO_cont.comp ((hM a j).comp B.e_symm_cont))
    · simp [cob]
    · simp [cob, actVB, TensorProduct.sub_tmul]
  refine ⟨_, add_mem hz hcob, ?_⟩
  have hy : ∀ g : ↥Gw, ∃ y : Fin k → FractionRing O, (∀ a, Br.toLLK B (y a) =
      (z + cob (matRep (Br.locM B M)) m) (B.e g) a) ∧ c.1 g = Submodule.Quotient.mk y := by
    intro g
    obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective _ (c.1 g)
    have hg : Br.phi B k (c.1 (B.e.symm (B.e g))) = _ := h (B.e g)
    rw [MulEquiv.symm_apply_apply, ← hu] at hg
    obtain ⟨n, hn⟩ : Br.vecS B k u - (z (B.e g) + ((Br.locM B M (B.e g)).mulVec m - m)) ∈
      stdG (Br.Ow B) (Br.LLw B) k := (Submodule.Quotient.eq _).1 hg
    refine ⟨fun a => u a - algebraMap O _ (B.eO.symm (n a)), fun a => ?_, ?_⟩
    · have h1 : algebraMap (Br.Ow B) (Br.LLw B) (n a) =
        Br.toLLK B (u a) - (z + cob (matRep (Br.locM B M)) m) (B.e g) a := congrFun hn a
      rw [map_sub, Formalism.MainNotions.N.Br.portHelper7b29d4a49709, RingEquiv.apply_symm_apply, h1, sub_sub_cancel]
    · rw [← hu]
      refine (Submodule.Quotient.eq _).2 ⟨fun a => B.eO.symm (n a), funext fun a => ?_⟩
      simp
  choose y h1 h2 using hy
  exact ⟨y, h1, h2⟩
