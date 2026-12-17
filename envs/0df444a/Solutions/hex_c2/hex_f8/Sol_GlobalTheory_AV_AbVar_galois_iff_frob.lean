-- Prove2me | solution 1 for GlobalTheory.AV.AbVar.galois_iff_frob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:03:20.809643+00:00
-- url     : https://prove2.me/submissions/7416a7de-071a-40a4-8f0a-defa0eb1ef11

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_65.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusTateGaloisActionStatement
import Definitions.hex_00.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePointsFixedFrobeniusPowerStatement
import Definitions.hex_d5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TlLevSurjKer
import Definitions.hex_de.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateModuleFreeFinrankTwoMulDim
import Definitions.hex_57.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisEquivariantIffFrobeniusCommute
import Theorems.hex_ef.hex_ca.Thm_GlobalTheory_AV_AbVar_mem_galHomT_iff
import Theorems.hex_b4.hex_23.Thm_GlobalTheory_AV_AbVar_galT_mem_of_frob
import Theorems.hex_cf.hex_1c.Thm_GlobalTheory_AV_AbVar_galV_mem_of_frob
import Theorems.hex_6e.hex_56.Thm_GlobalTheory_AV_AbVar_mem_galHomV_iff
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_8c.hex_42.Thm_Formalism_HC_Der_frob


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar
namespace GlobalTheory.AV.AbVar
theorem _root_.solution : ∀ (K : Type) [Field K] [Fintype K] (l : ℕ) [Fact l.Prime], (l : K) ≠ 0 → ∀ (A B : AbVar K), (∀ φ : Tl l A →ₗ[ℤ_[l]] Tl l B, φ ∈ galHomT l A B ↔ φ ∘ₗ tend l A (frob A) = tend l B (frob B) ∘ₗ φ) ∧ (∀ φ : Vl l A →ₗ[ℚ_[l]] Vl l B, φ ∈ galHomV l A B ↔ φ ∘ₗ vend l A (toEnd0 A (frob A)) = vend l B (toEnd0 B (frob B)) ∘ₗ φ) ∧ (∀ W : Submodule ℤ_[l] (Tl l A), (∀ t ∈ W, tend l A (frob A) t ∈ W) → ∀ (σ : Gal K), ∀ t ∈ W, galT l A σ t ∈ W) ∧ ∀ W : Submodule ℚ_[l] (Vl l A), (∀ t ∈ W, vend l A (toEnd0 A (frob A)) t ∈ W) → ∀ (σ : Gal K), ∀ t ∈ W, galV l A σ t ∈ W :=
  fun _ _ _ l _ hl A B => ⟨mem_galHomT_iff l A B, mem_galHomV_iff l hl A B,
    fun W hW σ t ht => galT_mem_of_frob l hl A W hW σ t ht,
    fun W hW σ w hw => galV_mem_of_frob l hl A W hW σ w hw⟩
end GlobalTheory.AV.AbVar
