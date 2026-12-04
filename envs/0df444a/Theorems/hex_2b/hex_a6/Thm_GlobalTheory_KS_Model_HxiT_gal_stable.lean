-- Prove2me | Theorems.hex_2b.hex_a6.Thm_GlobalTheory_KS_Model_HxiT_gal_stable
-- name    : GlobalTheory.KS.Model.HxiT_gal_stable
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T05:46:00.127486+00:00
-- url     : https://prove2.me/theorems/2ba6c9b0-7e0f-5af9-aa2d-ceba4160772d
-- title:
--   Model: Hxi T gal stable
-- statement:
--   The Model construction uses the Hxi T gal stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NontrivialOfArtinQE.lean#L168-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NontrivialOfArtinQE.lean#L168-L174

import Mathlib
import Definitions.hex_27.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CircleAsphGNontrivial
import Definitions.hex_c7.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HxiTZeroComb
import Definitions.hex_2f.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NontrivialOfArtinQE
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KS
open GlobalTheory.KS.Model
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.EtC GlobalTheory.UPel.HT
open scoped TensorProduct
variable {S : Scheme.{0}} {O : Type} [Ring O]
variable (l : ℕ) [Fact l.Prime] {E : Type} [CommRing E] [Algebra ℚ_[l] E]
variable {k : Type} [Field k] (Ω : Type) [Field Ω] [Algebra k Ω]

theorem GlobalTheory.KS.Model.HxiT_gal_stable {A : Over S} [GrpObj A] (act : OActN O A) (p : S ⟶ Spec (CommRingCat.of k)) {m : ℕ}
    (ε : Matrix (Fin m) (Fin m) O →₀ E) (d : ℕ) (t i : ℤ) (σ : Ω ≃ₐ[k] Ω)
    (x : HEt l E (GlobalTheory.Et.geom Ω ((pow A m).hom ≫ p)) (i + d) t)
    (hx : x ∈ HxiT l act p (Spec.map (CommRingCat.ofHom (algebraMap k Ω))) ε d t i) :
    galEt l E Ω ((pow A m).hom ≫ p) (i + d) t σ x ∈ HxiT l act p (Spec.map (CommRingCat.ofHom (algebraMap k Ω))) ε d t i := by sorry
