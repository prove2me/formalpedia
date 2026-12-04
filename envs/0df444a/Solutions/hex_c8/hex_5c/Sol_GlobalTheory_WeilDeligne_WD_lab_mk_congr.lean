-- Prove2me | solution 1 for GlobalTheory.WeilDeligne.WD.lab_mk_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:34:34.53412+00:00
-- url     : https://prove2.me/submissions/83ac9595-9635-4071-acfc-cba5aee85293

import Mathlib
import Definitions.hex_84.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MonodromyZeroOfWeilDeligneRepClassIff
import Definitions.hex_41.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TeichmullerRoots
import Definitions.hex_58.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DepthZeroLabelsOfLabelLaws
import Definitions.hex_25.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_RootsCharpolyPowEqMapPow
import Definitions.hex_65.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTameGenAt
import Definitions.hex_d5.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTeichmullerMaps
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCongOfCongOnFixed
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Theorems.hex_3f.hex_82.Thm_GlobalTheory_WeilDeligne_WDRep_charpoly_tamePart_congr
import Theorems.hex_15.hex_2e.Thm_GlobalTheory_WeilDeligne_WD_lab_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.CyclotomicNorms Polynomial TensorProduct Module
open GlobalTheory GlobalTheory.WeilDeligne
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
variable {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
variable [IsAlgClosure E Ω]
variable {g : ℕ} [Fact g.Prime]
open GlobalTheory.WeilDeligne.WD
variable {h : IsPlaceOver A w} {τ : Fbar g →* ℂ} {γ : G E Ω}
variable {V V' : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']
namespace GlobalTheory.WeilDeligne.WD
theorem _root_.solution {a : WDRep h V} {b : WDRep h V'} (e : V ≃ₗ[ℂ] V')
    (he : ∀ σ : Weil h, (σ : G E Ω) ∈ Ine (F := E) A → ∀ v, e (a.ρ σ v) = b.ρ σ (e v))
    (τ : Fbar g →* ℂ) (γ : G E Ω) : lab τ γ (mk a) = lab τ γ (mk b) :=
  lab_congr fun hγ => by
    rw [tameEig_mk _ (Ine_le_Weil h hγ), tameEig_mk _ (Ine_le_Weil h hγ),
      WDRep.charpoly_tamePart_congr e he hγ]
end GlobalTheory.WeilDeligne.WD
