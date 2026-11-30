-- Prove2me | solution 1 for GlobalTheory.PsiShiftProof.map_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:56:17.388615+00:00
-- url     : https://prove2.me/submissions/fc823017-b7b8-4542-aa64-d0dc00912a70

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
import Definitions.hex_fb.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZpowSmulMem
import Definitions.hex_7e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompOneAddPowMul
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Theorems.hex_ee.hex_46.Thm_GlobalTheory_PsiShiftProof_mem_Dp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PsiShiftProof
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam GlobalTheory.PhiGam.Inh GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters GlobalTheory.PsiLemmaCompare
variable {k : Type} [Field k]
namespace GlobalTheory.PsiShiftProof
theorem _root_.solution {σ : k⸨X⸩ →+* k⸨X⸩} (hint : ∀ a : k⟦X⟧, ∃ b : k⟦X⟧, σ (a : k⸨X⸩) = (b : k⸨X⸩)) {e : ℕ}
    (hv : ∃ u : (k⟦X⟧)ˣ, σ (vv k) = ((u : k⟦X⟧) : k⸨X⸩) * vv k ^ e) {a : ℤ} {x : k⸨X⸩} (hx : x ∈ Dp k a) :
    σ x ∈ Dp k (e * a) := by
  obtain ⟨u, hu⟩ := hv
  obtain ⟨b, rfl⟩ := mem_Dp.1 hx
  obtain ⟨c, hc⟩ := hint b
  refine mem_Dp.2 ⟨((u ^ a : (k⟦X⟧)ˣ) : k⟦X⟧) * c, ?_⟩
  have : ((((u ^ a : (k⟦X⟧)ˣ) : k⟦X⟧)) : k⸨X⸩) = (((u : k⟦X⟧)) : k⸨X⸩) ^ a := by
    have h := map_zpow (Units.map (HahnSeries.ofPowerSeries ℤ k).toMonoidHom) u a
    have h2 := congrArg Units.val h
    rw [Units.val_zpow_eq_zpow_val] at h2
    exact h2
  rw [map_mul, map_zpow₀, hu, hc, map_mul, this, mul_zpow, zpow_mul, zpow_natCast]
  ring
end GlobalTheory.PsiShiftProof
