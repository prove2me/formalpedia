-- Prove2me | solution 1 for GlobalTheory.HolDict.Lowering.exists_wt_of_inner_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T22:49:47.429099+00:00
-- url     : https://prove2.me/submissions/865d5291-0a24-46e1-aaf6-85e861f568b8

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_86.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVectorsSubspaceStableSobolevFormDerivStatement
import Definitions.hex_a1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexifiedDerivedActionIsLieActionStatement
import Definitions.hex_22.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactTypeInCompactStableSubmoduleStatement
import Definitions.hex_dc.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VoganNormSqHolomorphicLowestKTypeSubRootLtStatement
import Definitions.hex_71.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKtypeHolomorphicKilledByLoweringRoots
import Theorems.hex_eb.hex_9b.Thm_GlobalTheory_HolDict_Lowering_kset_star
import Theorems.hex_39.hex_82.Thm_GlobalTheory_HolDict_Lowering_inner_kset
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.Lowering
open Formalism.REAL
variable {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool} {σ : Mt n → (H →L[ℂ] H)}
namespace GlobalTheory.HolDict.Lowering
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) {S : Submodule ℂ H} [FiniteDimensional ℂ S]
    (hS : IsKStableOn ε σ S) {ν : Fin n → ℝ} {y : H} (hy : IsWtOn (Kset ε) σ ν y) {w : H} (hw : w ∈ S)
    (hwy : ⟪w, y⟫_ℂ ≠ 0) : ∃ y' ∈ S, y' ≠ 0 ∧ IsWtOn (Kset ε) σ ν y' := by
  haveI : CompleteSpace S := FiniteDimensional.complete ℂ S
  have key : ∀ s ∈ S, ⟪s, S.starProjection y⟫_ℂ = ⟪s, y⟫_ℂ := by
    intro s hs
    rw [← Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hs]
  have hm : S.starProjection y ∈ S := Submodule.starProjection_apply_mem S y
  refine ⟨S.starProjection y, hm, fun h => hwy ?_, fun θ hθ => ?_⟩
  · rw [← key w hw, h, inner_zero_right]
  · rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ)]
    set s := σ (tor θ) (S.starProjection y) -
      Complex.exp (((∑ a, ν a * θ a : ℝ) : ℂ) * Complex.I) • S.starProjection y with hs
    have hsS : s ∈ S := S.sub_mem (hS _ hθ _ hm) (S.smul_mem _ hm)
    calc ⟪s, s⟫_ℂ = ⟪s, σ (tor θ) (S.starProjection y) -
      Complex.exp (((∑ a, ν a * θ a : ℝ) : ℂ) * Complex.I) • S.starProjection y⟫_ℂ := by rw [← hs]
      _ = 0 := by
        rw [inner_sub_right, inner_smul_right, key s hsS, inner_kset hσ hθ,
          key _ (hS _ (kset_star hθ) _ hsS), ← inner_kset hσ hθ, hy θ hθ, inner_smul_right, sub_self]
end GlobalTheory.HolDict.Lowering
