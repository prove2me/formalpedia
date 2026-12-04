-- Prove2me | solution 1 for GlobalTheory.HolDict.BorelK.isWtOn_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:19:52.925704+00:00
-- url     : https://prove2.me/submissions/1e35ab18-5a17-4c6b-b4dd-583ee116800c

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_a1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexifiedDerivedActionIsLieActionStatement
import Definitions.hex_32.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtremalLowestKtypeKilledByCompactRoots
import Theorems.hex_50.hex_25.Thm_GlobalTheory_HolDict_BorelK_inner_rep
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.HolDict.BorelK
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Mt n → (H →L[ℂ] H)}
private theorem mem_UJset_of_mem_Kset_divisor {g : Mt n} (hg : g ∈ Formalism.REAL.Kset ε) : g ∈ UJset ε := by
  obtain ⟨hu, hc⟩ := hg
  have hgg : gᴴ * g = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hu
  show gᴴ * Formalism.REAL.Jm ε * g = Formalism.REAL.Jm ε
  rw [Matrix.mul_assoc, ← hc, ← Matrix.mul_assoc, hgg, Matrix.one_mul]
end GlobalTheory.HolDict.BorelK
end
end

set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.BorelK
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Mt n → (H →L[ℂ] H)}
namespace GlobalTheory.HolDict.BorelK
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (S : Submodule ℂ H) [FiniteDimensional ℂ S] (hS : IsKStableOn ε σ S)
    {μ : Fin n → ℝ} {w : H} (hw : IsWtOn (Formalism.REAL.Kset ε) σ μ w) :
    IsWtOn (Formalism.REAL.Kset ε) σ μ (S.starProjection w) := by
  intro θ hθ
  have hw' := hw θ hθ
  have hSt : ∀ v ∈ S, σ (Matrix.diagonal fun a => Complex.exp ((θ a : ℂ) * Complex.I)) v ∈ S := hS _ hθ
  let f : S →ₗ[ℂ] S := (σ (Matrix.diagonal fun a => Complex.exp ((θ a : ℂ) * Complex.I)) : H →ₗ[ℂ] H).restrict hSt
  have hfi : Function.Injective f := by
    intro x y hxy
    have h1 : σ (Matrix.diagonal fun a => Complex.exp ((θ a : ℂ) * Complex.I)) (x : H) =
        σ (Matrix.diagonal fun a => Complex.exp ((θ a : ℂ) * Complex.I)) (y : H) := congrArg Subtype.val hxy
    have h2 := hσ.2.1 _ (mem_UJset_of_mem_Kset_divisor hθ) ((x : H) - y)
    rw [map_sub, h1, sub_self, norm_zero] at h2
    exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp h2.symm))
  have hfs : Function.Surjective f := LinearMap.injective_iff_surjective.mp hfi
  have key : S.starProjection (σ (Matrix.diagonal fun a => Complex.exp ((θ a : ℂ) * Complex.I)) w) =
      σ (Matrix.diagonal fun a => Complex.exp ((θ a : ℂ) * Complex.I)) (S.starProjection w) := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hSt _ (by rw [Submodule.starProjection_apply]; exact Submodule.coe_mem _))
    intro y hy
    obtain ⟨y', hy'⟩ := hfs ⟨y, hy⟩
    have hy'' : σ (Matrix.diagonal fun a => Complex.exp ((θ a : ℂ) * Complex.I)) (y' : H) = y :=
      congrArg Subtype.val hy'
    rw [← hy'', ← map_sub, inner_rep hσ hθ]
    exact S.starProjection_inner_eq_zero w y' y'.2
  rw [← key, hw', map_smul]
end GlobalTheory.HolDict.BorelK
