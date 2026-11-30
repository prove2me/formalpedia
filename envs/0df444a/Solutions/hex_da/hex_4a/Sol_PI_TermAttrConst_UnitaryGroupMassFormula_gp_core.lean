-- Prove2me | solution 1 for PI.TermAttrConst.UnitaryGroupMassFormula.gp_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:19:32.453605+00:00
-- url     : https://prove2.me/submissions/5422df3f-d649-4ef9-8b02-4747d44885b3

import Mathlib
import Definitions.hex_4e.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_LocPBLatTransport
import Definitions.hex_1d.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GpLocPSubE
import Theorems.hex_4e.hex_5e.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gp_le_locP
import Theorems.hex_8d.hex_67.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_locP_mono
import Theorems.hex_d7.hex_e5.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_locP_locP_le
import Theorems.hex_3d.hex_81.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gp_locP_sub_E
import Theorems.hex_2c.hex_31.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gp_mem_K

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.TermAttrConst PI.TermAttrConst.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable (p : Ideal (𝓞 E)) [p.IsPrime]
namespace PI.TermAttrConst.UnitaryGroupMassFormula
theorem _root_.solution {M Λ N : Submodule (𝓞 E) S.V} {U : Submodule E S.V} {c : E}
    (hsat : ∀ w ∈ Formalism.HermitianLatticesTheory.localization₂ p Λ, w ∈ U → w ∈ Formalism.HermitianLatticesTheory.localization₂ p M) (hMU : ∀ w ∈ M, w ∈ U)
    (hN : N ≤ Formalism.HermitianLatticesTheory.localization₂ p Λ) {t s t' s' v w : S.V}
    (hv : v = c⁻¹ • (t - s)) (hvΛ : v ∈ Formalism.HermitianLatticesTheory.localization₂ p Λ) (hs : s ∈ U)
    (hs' : s' ∈ Formalism.HermitianLatticesTheory.localization₂ p M) (hw : w = c⁻¹ • (t' - s')) (hwN : w ∈ N)
    (hH : t - t' ∈ gpK p M N c) : v ∈ Formalism.HermitianLatticesTheory.localization₂ p (M ⊔ N) := by
  by_cases hc : c = 0
  · rw [hv, hc, inv_zero, zero_smul]
    exact zero_mem _
  obtain ⟨μ, hμ, ν, hν, he⟩ := (gp_mem_K p).1 hH
  have hq : v - w - ν = c⁻¹ • (μ - s + s') := by
    have ht : t = t' + (μ + c • ν) := by rw [← he]; abel
    rw [hv, hw, ht, show t' + (μ + c • ν) - s = (μ - s + s') + (t' - s') + c • ν by abel, smul_add, smul_add,
      smul_smul, inv_mul_cancel₀ hc, one_smul]
    abel
  have hqU : v - w - ν ∈ U := by
    rw [hq]
    refine U.smul_mem _ (U.add_mem (U.sub_mem (gp_locP_sub_E p hMU hμ) hs) (gp_locP_sub_E p hMU hs'))
  have hqΛ : v - w - ν ∈ Formalism.HermitianLatticesTheory.localization₂ p Λ :=
    sub_mem (sub_mem hvΛ (locP_locP_le p Λ (gp_le_locP p _ (hN hwN))))
      (locP_locP_le p Λ (locP_mono p hN hν))
  have hqM := hsat _ hqΛ hqU
  have hv' : v = (v - w - ν) + w + ν := by abel
  rw [hv']
  refine add_mem (add_mem (locP_mono p le_sup_left hqM) ?_) (locP_mono p le_sup_right hν)
  exact gp_le_locP p _ (Submodule.mem_sup_right hwN)
end PI.TermAttrConst.UnitaryGroupMassFormula
