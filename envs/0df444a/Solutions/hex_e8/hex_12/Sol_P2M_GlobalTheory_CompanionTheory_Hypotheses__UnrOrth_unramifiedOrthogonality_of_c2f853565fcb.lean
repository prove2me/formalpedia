-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_unramifiedOrthogonality_of_c2f853565fcb
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T03:34:12.464888+00:00
-- url     : https://prove2.me/submissions/65d75529-5239-443d-9c32-e69056b391f1

import Mathlib
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_75.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardDualZmodModuleEqCard
import Definitions.hex_39.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedDualEvalBidualApply
import Definitions.hex_ab.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ContinuousCompOfIsOpenKer
import Theorems.hex_6e.hex_75.Thm_GlobalTheory_DualSide_contAction_twDual
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_DualSide_finite_TDual
import Theorems.hex_a2.hex_55.Thm_GlobalTheory_TameQuot_closure_frob_sup_Ine
import Theorems.hex_04.hex_92.Thm_GlobalTheory_TameQuot_exists_degMod
import Theorems.hex_32.hex_0d.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_annihilators_of_0d1113cc3628
import Theorems.hex_74.hex_03.Thm_ReciprocityTheory_Gal_continuous_cycZ
import Theorems.hex_52.hex_43.Thm_ReciprocityTheory_Gal_cycZ_toZModPow_eq
import Theorems.hex_3e.hex_50.Thm_ReciprocityTheory_Gal_exists_isFrob
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
namespace GlobalTheory.TameQuot
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
end GlobalTheory.TameQuot
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
namespace GlobalTheory.TameQuot
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
end GlobalTheory.TameQuot
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module
namespace GlobalTheory.WeilDeligne
variable {E Ω : Type*} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {l : ℕ} [Fact l.Prime]
end GlobalTheory.WeilDeligne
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
open ReciprocityTheory.Gal Representation
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.UnrOrth
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual GlobalTheory.TameQuot GlobalTheory.WeilDeligne
theorem solution (hF : LocalFiniteness) (hD : LocalTateDuality)
    (hE : LocalEulerChar) : UnramifiedOrthogonality := by
  intro F Ω _ _ _ _ _ l _ r M _ _ _ _ _ A rho v hr hA hl hI hc
  have : NeZero (l ^ r) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  obtain ⟨φ, hφ⟩ := exists_isFrob hA
  have hgen := closure_frob_sup_Ine F Ω A v hA ⟨φ, hφ.1⟩ hφ
  have hdeg : ∀ N : ℕ, 0 < N → ∃ d : Dec (F := F) A →* Multiplicative (ZMod N),
      IsOpen (d.ker : Set (Dec (F := F) A)) ∧
      (∀ σ ∈ (Ine (F := F) A).subgroupOf (Dec (F := F) A), d σ = 1) ∧
      d ⟨φ, hφ.1⟩ = Multiplicative.ofAdd 1 := fun N hN => by
    obtain ⟨d, h1, h2, h3⟩ := exists_degMod F Ω A v hA (closure_frob_sup_Ine F Ω A v hA) N hN
    exact ⟨d, h1, fun σ hσ => h2 σ hσ, h3 _ hφ⟩
  have hχ : ContAction (charRep ((cycMod F Ω l r).comp (Dec (F := F) A).subtype)) :=
    contAction_muDec A l r
  have hχI : ∀ σ ∈ (Ine (F := F) A).subgroupOf (Dec (F := F) A),
      ((cycMod F Ω l r).comp (Dec (F := F) A).subtype) σ = 1 := fun σ hσ => by
    refine Units.ext ?_
    change PadicInt.toZModPow r ((cycZ F Ω l σ.1 : ℤ_[l]ˣ) : ℤ_[l]) = 1
    rw [cycZ_of_mem_Ine hA hl (σ := σ.1) hσ]
    simp
  have : Finite (TDual (ZMod (l ^ r)) M) := GlobalTheory.DualSide.finite_TDual
  have hcT := GlobalTheory.DualSide.contAction_twDual hχ hc
  obtain ⟨-, f1, -, -⟩ := hF F Ω l r M A rho v hr hA hc
  obtain ⟨-, f1', -, -⟩ := hF F Ω l r _ A _ v hr hA hcT
  obtain ⟨⟨inv⟩, -, hb, hb', h20⟩ := hD F Ω l r M A rho v hr hA hc
  exact annihilators_of _ hχ rho hc _ ⟨φ, hφ.1⟩ hgen hdeg hχI (fun σ hσ => hI σ hσ) f1 f1' inv
    hb hb' h20 ((hE F Ω l r M A rho v hr hA hc).2 hl)
