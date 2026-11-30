-- Prove2me | solution 1 for GlobalTheory.TopSteps.CharAllCoef.isLocallyConstant_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:44:34.139703+00:00
-- url     : https://prove2.me/submissions/9a18a1d3-01f3-45ca-9c41-884ca0525f22

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodCoefficientRingPadicIntegersFinExt
import Definitions.hex_91.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocallyConstantTwCoef
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f8.hex_8f.Thm_GlobalTheory_Cyc_IsCyc_norm_le_one
import Theorems.hex_99.hex_2a.Thm_GlobalTheory_UnramValue_norm_le_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct
open ReciprocityTheory.Def (Z1 H1)
open GlobalTheory GlobalTheory.TopSteps GlobalTheory.TopSteps.CharAllCoef
variable {O G : Type} [CommRing O] [Group G] [TopologicalSpace G]
namespace GlobalTheory.TopSteps.CharAllCoef
theorem _root_.solution {l : ℕ} [Fact l.Prime] [Algebra ℤ_[l] O] {Y : Type} [AddCommGroup Y] [Module O Y]
    [Finite Y] (m : Y) : IsLocallyConstant fun a : ℤ_[l] => algebraMap ℤ_[l] O a • m := by
  rw [IsLocallyConstant.iff_exists_open]
  intro a
  have hN : (Nat.card Y : ℤ_[l]) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  refine ⟨Metric.ball a ‖(Nat.card Y : ℤ_[l])‖, Metric.isOpen_ball, Metric.mem_ball_self (norm_pos_iff.mpr hN), ?_⟩
  intro b hb
  rw [mem_ball_iff_norm] at hb
  have hd : (Nat.card Y : ℤ_[l]) ∣ b - a := by
    rcases ValuationRing.dvd_total (Nat.card Y : ℤ_[l]) (b - a) with h | ⟨d, hd⟩
    · exact h
    · exfalso
      rw [hd, norm_mul] at hb
      have := PadicInt.norm_le_one d
      nlinarith [norm_nonneg (b - a)]
  obtain ⟨d, hd⟩ := hd
  rw [← sub_eq_zero, ← sub_smul, ← map_sub, hd, mul_comm, map_mul, mul_smul, map_natCast,
    Nat.cast_smul_eq_nsmul, card_nsmul_eq_zero', smul_zero]
end GlobalTheory.TopSteps.CharAllCoef
