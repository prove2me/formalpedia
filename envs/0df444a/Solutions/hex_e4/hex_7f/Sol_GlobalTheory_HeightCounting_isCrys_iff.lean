-- Prove2me | solution 1 for GlobalTheory.HeightCounting.isCrys_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:56:46.113083+00:00
-- url     : https://prove2.me/submissions/7adb37c4-7402-4bbe-805a-e4691be77b85

import Mathlib
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_71.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxUnramifiedSubfieldConjIff
import Theorems.hex_b6.hex_f9.Thm_GlobalTheory_HeightCounting_finrank_eq_of_mem_iff
import Theorems.hex_66.hex_a4.Thm_GlobalTheory_HeightCounting_mem_maxUnramifiedSubfield_conj_iff
import Theorems.hex_ba.hex_8a.Thm_GlobalTheory_HeightCounting_mem_Dcris_iff
import Theorems.hex_44.hex_a2.Thm_GlobalTheory_CoeffExt_mem_Dcris_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open GlobalTheory GlobalTheory.HeightCounting
variable {l : ℕ} [Fact l.Prime]
variable (P : LocPrime l) (g : GQ l) {K₁ K₂ : FinExt l} (hK : ∀ x, x ∈ K₁.1 ↔ g x ∈ K₂.1)
include hK
variable {LL : Type} [Field LL] [Algebra ℚ_[l] LL] {V : Type} [AddCommGroup V] [Module LL V] [Module ℚ_[l] V]
  [IsScalarTower ℚ_[l] LL V] {ρ₁ : Representation LL ↥(GK K₁) V} {ρ₂ : Representation LL ↥(GK K₂) V}
variable (hρ : ∀ (σ₁ : ↥(GK K₁)) (σ₂ : ↥(GK K₂)), (σ₂ : GQ l) * g = g * σ₁ → ρ₁ σ₁ = ρ₂ σ₂)
include hρ
namespace GlobalTheory.HeightCounting
theorem _root_.solution : IsCrys (P.PD K₁) ρ₁ ↔ IsCrys (P.PD K₂) ρ₂ := by
  rw [IsCrys, IsCrys, finrank_eq_of_mem_iff _ _ _ (mem_Dcris_iff P g hK hρ),
    (conjField g (mem_maxUnramifiedSubfield_conj_iff g hK)).toLinearEquiv.finrank_eq]
end GlobalTheory.HeightCounting
