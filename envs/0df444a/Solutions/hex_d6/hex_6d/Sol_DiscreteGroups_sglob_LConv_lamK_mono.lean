-- Prove2me | solution 1 for DiscreteGroups.sglob.LConv.lamK_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:22:41.757832+00:00
-- url     : https://prove2.me/submissions/9674caf5-e3d0-4b73-b4ca-72174722e76b

import Mathlib
import Definitions.hex_5a.hex_b8.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvSepB
import Definitions.hex_63.hex_58.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvSepL
import Theorems.hex_98.hex_d4.Thm_DiscreteGroups_sglob_LConv_cK_ne_zero
import Theorems.hex_4e.hex_04.Thm_DiscreteGroups_sglob_LConv_delta_avg
import Theorems.hex_e9.hex_7d.Thm_DiscreteGroups_sglob_LConv_formI_delta_le
import Theorems.hex_ed.hex_b1.Thm_DiscreteGroups_sglob_LConv_isInvForm_formI
import Theorems.hex_c0.hex_00.Thm_DiscreteGroups_sglob_LConv_rhoW_delta


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.LocLanglands GlobalTheory.Whittaker Topology
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}
  {ψ : AddChar k Circle}
namespace DiscreteGroups.sglob.LConv
theorem _root_.solution {I : (GL (Fin m) k → ℂ) →ₗ[ℂ] ℂ} (hI : PosInt I)
    {B : WT (m := m) ψ →ₗ⋆[ℂ] WT (m := m) ψ →ₗ[ℂ] ℂ} (hB : IsInvForm (rhoW ψ) B)
    {K K' : Subgroup (GL (Fin m) k)} (hK : Good ψ K) (hK' : Good ψ K') (hle : K' ≤ K) {y : WT (m := m) ψ}
    (hy : ∀ κ ∈ K, rhoW ψ κ y = y) : lamK ψ I B K' y = lamK ψ I B K y := by
  have h1 : ∀ κ ∈ K, ∀ x, B y (rhoW ψ κ x) = B y x := fun κ hκ x => by
    calc B y (rhoW ψ κ x) = B (rhoW ψ κ y) (rhoW ψ κ x) := by rw [hy κ hκ]
      _ = B y x := hB.2.2 κ y x
  have h2 : ∀ κ ∈ K, ∀ x, formI ψ I (delta ψ K) (rhoW ψ κ x) = formI ψ I (delta ψ K) x := fun κ hκ x => by
    calc formI ψ I (delta ψ K) (rhoW ψ κ x) = formI ψ I (rhoW ψ κ (delta ψ K)) (rhoW ψ κ x) := by
          rw [rhoW_delta hκ]
      _ = _ := (isInvForm_formI hI).2.2 κ _ x
  have h := delta_avg hK hK' hle (B y) (formI ψ I (delta ψ K)) h1 h2
  rw [formI_delta_le I hK hK' hle] at h
  rw [lamK, lamK, div_eq_div_iff (cK_ne_zero hI hK') (cK_ne_zero hI hK)]
  exact h
end DiscreteGroups.sglob.LConv
