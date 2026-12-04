-- Prove2me | Theorems.hex_31.hex_44.Thm_GlobalTheory_GeoLevel_exists_endo_approx_of_keeps_hat
-- name    : GlobalTheory.GeoLevel.exists_endo_approx_of_keeps_hat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:07:05.397199+00:00
-- url     : https://prove2.me/theorems/3144d7e1-79a8-5482-9139-226db0015cc1
-- title:
--   Geo Level: exists endo approx of keeps hat
-- statement:
--   The Geo Level construction uses the exists endo approx of keeps hat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeCongruenceEndomorphism.lean#L19-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeCongruenceEndomorphism.lean#L19-L49

import Mathlib
import Definitions.hex_39.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPinnedOfIsUnf
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicElementLatticeFullAndCompletion
import Definitions.hex_d5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongruenceLatticeFractionalMultipleAgree
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicCompletionRationalPointsAndApproximation
import Definitions.hex_64.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLinearApproxTower
import Definitions.hex_12.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCongruenceEndomorphism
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
open GlobalTheory GlobalTheory.GeoLevel
open NumberField IsDedekindDomain GlobalTheory.AdLat
open scoped TensorProduct Matrix

theorem GlobalTheory.GeoLevel.exists_endo_approx_of_keeps_hat {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {n : ℕ} (L Λ : Submodule (𝓞 E) (Fin n → E)) (g : GL (Fin n) (RA F E)) (h1 : L.FG)
    (h2 : Submodule.span E (L : Set (Fin n → E)) = ⊤)
    (hΛ : (Λ : Set (Fin n → E)) = latOf F (g : Matrix (Fin n) (Fin n) (RA F E)) L)
    (hg : ∀ z ∈ hat F (L : Set (Fin n → E)), (g : Matrix (Fin n) (Fin n) (RA F E)) *ᵥ z ∈ hat F (L : Set (Fin n → E)))
    {La : Type} [AddCommGroup La] [Module (𝓞 E) La] (ι : La →ₗ[𝓞 E] (Fin n → E)) (hi : Function.Injective ι)
    (hr : LinearMap.range ι = L) (N : ℕ) (hN : 0 < N) :
    ∃ γ₀ : La →ₗ[𝓞 E] La, ∀ a, ∃ w ∈ hat F (L : Set (Fin n → E)),
      (g : Matrix (Fin n) (Fin n) (RA F E)) *ᵥ (fv F (ι a)) - fv F (ι (γ₀ a)) = N • w := by sorry
