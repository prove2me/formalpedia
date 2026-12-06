-- Prove2me | solution 1 for GlobalTheory.AcrisDisc.norm_locMap_acris0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T20:48:00.771859+00:00
-- url     : https://prove2.me/submissions/a631a2c7-8f7a-4b99-a8fb-a37619dd3e73

import Mathlib
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_ad.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinSeedDiscNormBoundsStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_e5.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAcrisRingHomBounded
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_AcrisDisc_locMap_alg
import Theorems.hex_d9.hex_8a.Thm_GlobalTheory_AcrisDisc_norm_locMap_gen
import Theorems.hex_56.hex_f8.Thm_CrisZeroDividedPowersLe_Bridge_Acris0_le_of_dividedPowers
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a1.hex_21.Thm_GlobalTheory_BSP_DiscBasic_norm_add_le_max_disc
import Theorems.hex_2b.hex_a6.Thm_GlobalTheory_BSP_norm_toDisc_le
import Theorems.hex_49.hex_04.Thm_GlobalTheory_RingIface_Acris0_le_of_dividedPowers


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.AcrisDisc
variable {l : ℕ} [hl : Fact l.Prime] {K : FinExt l} (bk : BK K)
variable {bk}
namespace GlobalTheory.AcrisDisc
theorem _root_.solution (hL : ∀ y : bk.DA bk.ρ₀, ‖(l : bk.DA bk.ρ₀) * y‖ = (l : ℝ)⁻¹ * ‖y‖)
    (hθ : ∀ a : Ainf l, Per.θ l a = 0 → ‖bk.iA a‖ ≤ (l : ℝ)⁻¹)
    (y : Per.AinfP l) (hy : y ∈ Per.Acris0 l) : ‖locMap bk y‖ ≤ 1 := by
  let S : Subalgebra (Ainf l) (Per.AinfP l) :=
    { carrier := {y | ‖locMap bk y‖ ≤ 1}
      mul_mem' := fun {x y} a b => by
        change ‖locMap bk (x * y)‖ ≤ 1
        rw [map_mul]; exact (norm_mul_le _ _).trans (mul_le_one₀ a (norm_nonneg _) b)
      add_mem' := fun {x y} a b => by
        change ‖locMap bk (x + y)‖ ≤ 1
        rw [map_add]; exact (norm_add_le_max_disc _ _).trans (max_le a b)
      algebraMap_mem' := fun r => by
        change ‖locMap bk (algebraMap (Ainf l) (Per.AinfP l) r)‖ ≤ 1
        rw [locMap_alg]; exact norm_toDisc_le r }
  exact GlobalTheory.RingIface.Acris0_le_of_dividedPowers l S (fun x n y hx hn => norm_locMap_gen hL hθ y x hx n hn) hy
end GlobalTheory.AcrisDisc
