-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Tw.SheetD.density_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:10:35.036102+00:00
-- url     : https://prove2.me/submissions/4cc18f2a-673a-472f-b801-3b2dc45c64d2

import Mathlib
import Definitions.hex_32.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsHorizontalTwist
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_9b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFS
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_00.hex_43.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistHeightIntegralDecomposition
import Theorems.hex_54.hex_75.Thm_GlobalTheory_CompanionTheory_Ar_Tw_SheetD_glue_isSheet
import Theorems.hex_29.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_Tw_SheetD_sheet_of_twist_sheet
import Theorems.hex_14.hex_1e.Thm_GlobalTheory_CompanionTheory_Ar_Tw_eval_inc
import Theorems.hex_89.hex_d8.Thm_GlobalTheory_CompanionTheory_Ar_Tw_vMinus_root
import Theorems.hex_0f.hex_b0.Thm_GlobalTheory_CompanionTheory_Ar_Tw_vPlus_root
import Theorems.hex_a3.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_maDensity_congr_of_eventuallyEq
import Theorems.hex_cd.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_sheetIndep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Tw GlobalTheory.CompanionTheory.Ar.Tw.SheetD
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar.Tw
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.Tw.SheetD
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (p : ℕ) (Q : Ideal (MRing ι)) (e : ℕ) (Ψ : (((o : Option K) → Tb ι o) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)) (L' : Fin e → HermLine (Tb ι)) (A' : HermLine (Tb ι)) (L : Fin e → HermLine ι) (A : HermLine ι) (s : MRing ι) (v : Fin 2 → ℂ), p ≠ 0 → IsArithVar Q (e + 1) → IsArithVar (twist p Q) (e + 1) → IsGoodProj (twist p Q) Ψ → (∀ j, IsSmoothHerm (L' j)) → IsSmoothHerm A' → IsSectionOn (twist p Q) A' (inc s) → (v = vPlus p ∨ v = vMinus p) → (∀ j, ∀ z ∈ mcPts Q, (L' j).h (glue z v) = (L j).h z) → (∀ z ∈ mcPts Q, A'.h (glue z v) = A.h z) → ∀ᵐ y, ∀ w, sheetDensity (twist p Q) Ψ (pot L') (logNorm A' (inc s)) y (embL v w) = sheetDensity Q (pj v Ψ) (pot L) (logNorm A s) y w := by
  intro K _ ι _ p Q e Ψ L' A' L A s v hp hQ hT hΨ hL' hA' hs hv hLh hAh
  have hv1 : v 1 = 1 := by
    rcases hv with rfl | rfl <;> simp [vPlus, vMinus]
  have hvq : v 0 ^ 2 + (p : ℂ) * v 1 ^ 2 = 0 := by
    rcases hv with rfl | rfl
    · exact vPlus_root p
    · exact vMinus_root p
  obtain ⟨k0⟩ := hQ.1
  have hQh : IsMultiHomogIdeal Q := hQ.2.1.2.1
  filter_upwards [sheetIndep (Option K) (Tb ι) (twist p Q) e Ψ L' A' (inc s) hT hΨ hL' hA' hs] with y hind
  intro w
  by_cases hγ : ∃ γ, IsSheet Q (pj v Ψ) y w γ
  · have hg := hγ.choose_spec
    have hg1 := glue_isSheet hvq (by rw [hv1]; exact one_ne_zero) hg
    have hex : ∃ γ', IsSheet (twist p Q) Ψ y (embL v w) γ' := ⟨_, hg1⟩
    unfold sheetDensity
    rw [dif_pos hex, dif_pos hγ, hind _ _ _ hex.choose_spec hg1]
    have hlog : logNorm A' (inc s) (glue (hγ.choose y) v) = logNorm A s (hγ.choose y) := by
      rw [logNorm, logNorm, eval_inc, hAh _ hg.2.self_of_nhds.2.1]
    have hma : maDensity (fun j y' => pot L' j (glue (hγ.choose y') v)) y =
        maDensity (fun j y' => pot L j (hγ.choose y')) y := by
      refine maDensity_congr_of_eventuallyEq fun j => ?_
      filter_upwards [hg.2] with y' ⟨_, hm, _⟩
      simp only [pot, hLh j _ hm]
    rw [hlog, hma]
  · have hno : ¬ ∃ γ', IsSheet (twist p Q) Ψ y (embL v w) γ' := fun ⟨γ', h⟩ =>
      hγ (sheet_of_twist_sheet hp hQh k0 hvq hv1 h)
    unfold sheetDensity
    rw [dif_neg hno, dif_neg hγ]
end GlobalTheory.CompanionTheory.Ar.Tw.SheetD
