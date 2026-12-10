-- Prove2me | solution 1 for GlobalTheory.PDForm.ctr_lie_rules
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T14:48:56.428241+00:00
-- url     : https://prove2.me/submissions/a0a3cd8e-8716-4aca-ba0d-c89c9533f546

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_b4.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationContractionLieDerivativeDeRhamRules
import Theorems.hex_78.hex_84.Thm_GlobalTheory_PDForm_ctr_algebraMap
import Theorems.hex_f0.hex_15.Thm_P2M_GlobalTheory_PDForm_ctr___11b004c5bc04
import Theorems.hex_7f.hex_df.Thm_GlobalTheory_PDForm_ctr_mul
import Theorems.hex_72.hex_37.Thm_GlobalTheory_PDForm_ctr_ctr
import Theorems.hex_c2.hex_b2.Thm_GlobalTheory_PDForm_ctr_sgn
import Theorems.hex_5d.hex_2b.Thm_GlobalTheory_PDForm_ctr_mem
import Theorems.hex_e5.hex_89.Thm_GlobalTheory_PDForm_lie_mul
import Theorems.hex_10.hex_d4.Thm_GlobalTheory_PDForm_lie_algebraMap
import Theorems.hex_0f.hex_a4.Thm_GlobalTheory_PDForm_lie_D
import Theorems.hex_9b.hex_02.Thm_GlobalTheory_PDForm_lie_dDR
import Theorems.hex_5c.hex_38.Thm_GlobalTheory_PDForm_lie_ctr
import Theorems.hex_67.hex_d9.Thm_GlobalTheory_PDForm_lie_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
open GlobalTheory GlobalTheory.PDForm
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B] (v : Derivation R B B)
namespace GlobalTheory.PDForm
theorem _root_.solution : (∀ (R B : Type) [CommRing R] [CommRing B] [Algebra R B] (v : Derivation R B B), (∀ b, ctr v (algebraMap B (DR R B) b) = 0) ∧ (∀ ω, ctr v (ι1 ω) = algebraMap B (DR R B) (v.liftKaehlerDifferential ω)) ∧ (∀ x y, ctr v (x * y) = ctr v x * y + sgn x * ctr v y) ∧ (∀ x, ctr v (ctr v x) = 0) ∧ (∀ x, ctr v (sgn x) = -sgn (ctr v x)) ∧ ∀ (j : ℕ), ∀ x ∈ ⋀[B]^(j + 1) Ω[B⁄R], ctr v x ∈ ⋀[B]^j Ω[B⁄R]) ∧ ∀ (R B : Type) [CommRing R] [CommRing B] [Algebra R B] (v : Derivation R B B), (∀ x y, lie v (x * y) = lie v x * y + x * lie v y) ∧ (∀ b, lie v (algebraMap B (DR R B) b) = algebraMap B (DR R B) (v b)) ∧ (∀ b, lie v (ι1 (D R B b)) = ι1 (D R B (v b))) ∧ (∀ x, lie v (dDR R B x) = dDR R B (lie v x)) ∧ (∀ x, lie v (ctr v x) = ctr v (lie v x)) ∧ ∀ (j : ℕ), ∀ x ∈ ⋀[B]^j Ω[B⁄R], lie v x ∈ ⋀[B]^j Ω[B⁄R] :=
  ⟨fun _ _ _ _ _ v ↦ ⟨ctr_algebraMap v, ctr_ι v, ctr_mul v, ctr_ctr v, ctr_sgn v, fun _ _ hx ↦ ctr_mem v hx⟩,
    fun _ _ _ _ _ v ↦ ⟨lie_mul v, lie_algebraMap v, lie_D v, lie_dDR v, lie_ctr v, fun _ _ hx ↦ lie_mem v hx⟩⟩
end GlobalTheory.PDForm
