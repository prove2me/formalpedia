-- Prove2me | solution 1 for GlobalTheory.UnrWitt.exists_pow_mul_eq_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:57:24.947079+00:00
-- url     : https://prove2.me/submissions/c515683d-382d-4161-bc10-cab39b10e801

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_85.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_ProdOneSubPrimitiveRoots
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_78.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimePowMulEqThetaWitt
import Theorems.hex_98.hex_f7.Thm_GlobalTheory_UnrWitt_norm_l_Om
import Theorems.hex_8d.hex_41.Thm_GlobalTheory_UnrWitt_exists_of_int
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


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
open GlobalTheory GlobalTheory.UnrWitt
variable {l : ℕ} [hl : Fact l.Prime]
namespace GlobalTheory.UnrWitt
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (x : Om l), x ∈ K.1 →
    x ∈ MaximalUnramifiedExtension l → ∃ (n : ℕ) (w : Wq l bk.a),
      ((Per.θ l (wA l bk.a w) : OC l) : ℂ_[l]) = ((((l : Om l) ^ n * x : Om l)) : ℂ_[l]) := by
  intro l _ K bk x hxK hxU
  have hl1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖x‖ hl1
  have h1 : ‖(l : Om l) ^ n * x‖ ≤ 1 := by
    rw [norm_mul, norm_pow, norm_l_Om, inv_pow]
    rw [inv_mul_le_iff₀ (by positivity), mul_one]
    exact hn.le
  obtain ⟨w, hw⟩ := exists_of_int bk _ (mul_mem (pow_mem (natCast_mem _ l) n) hxK)
    (mul_mem (pow_mem (natCast_mem _ l) n) hxU) h1
  exact ⟨n, w, hw⟩
end GlobalTheory.UnrWitt
