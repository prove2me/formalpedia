-- Prove2me | solution 1 for GlobalTheory.MomOne.SmallTranslate.shift_eq_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T22:32:25.957565+00:00
-- url     : https://prove2.me/submissions/b99e8cec-182c-459a-8096-2f4e861d964b

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_e5.hex_81.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DvdAevalSubAevalTwo
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_1e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MultiplicativeShiftEqTranslateBySmallPoint
import Theorems.hex_ac.hex_5c.Thm_GlobalTheory_MomOne_SmallTranslate_shift_aeval
import Theorems.hex_34.hex_fe.Thm_GlobalTheory_MomOne_SmallTranslate_flow
import Theorems.hex_ee.hex_29.Thm_GlobalTheory_MomOne_SmallTranslate_bd_of_equation
import Theorems.hex_ea.hex_f0.Thm_GlobalTheory_MomOne_SmallTranslate_norm_constantCoeff_shift_lt
import Theorems.hex_a4.hex_e8.Thm_GlobalTheory_MomOne_SmallTranslate_solution_unique
import Theorems.hex_f2.hex_a9.Thm_GlobalTheory_MomOne_SmallTranslate_constantCoeff_equation
import Theorems.hex_6f.hex_fd.Thm_GlobalTheory_MomOne_Shift_DT_shiftS
import Theorems.hex_fa.hex_bc.Thm_GlobalTheory_MomOne_Shift_constantCoeff_shiftS
import Theorems.hex_35.hex_7c.Thm_GlobalTheory_MomOne_TaylorRead_hat_laws
import Theorems.hex_db.hex_8c.Thm_GlobalTheory_MomOne_ode_unique
import Theorems.hex_74.hex_f8.Thm_GlobalTheory_MomOne_uw_elliptic_flow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
noncomputable section
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.SmallTranslate
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.SmallTranslate
theorem _root_.solution : ∀ (q : ℕ) [Fact q.Prime] (M : Mdl q) (ω ζ : ℂ_[q]) (p : ℂ), M.MChart ω → M.At ω ζ p → hat M.ι (C ω * logS) (fun z => M.u (z + p)) = shiftS ζ (hat M.ι (C ω * logS) M.u) ∧ hat M.ι (C ω * logS) (fun z => M.w (z + p)) = shiftS ζ (hat M.ι (C ω * logS) M.w) := by
  intro q _ M ω ζ p hM hA
  obtain ⟨hOk, hℓ, hu, -⟩ := hM
  obtain ⟨hp, hζ, hev⟩ := hA
  obtain ⟨f0, f1, f2⟩ := flow M ω p hOk hp
  obtain ⟨g0, g1, g2⟩ := flow M ω 0 hOk (Or.inl (zero_mem _))
  simp only [add_zero] at g0 g1 g2
  obtain ⟨-, -, -, -, u0, w0, -, -, hs⟩ := uw_elliptic_flow q M hOk
  obtain ⟨-, -, hup, hwp, -⟩ := hs p hp
  obtain ⟨-, -, -, hc, -⟩ := TaylorRead.hat_laws q M.ι _ hℓ
  obtain ⟨-, h1, h2, h3, h4, h6, -⟩ := hOk
  have cu : constantCoeff (hat M.ι (C ω * logS) M.u) = 0 := by rw [hc, u0, map_zero]
  have cw : constantCoeff (hat M.ι (C ω * logS) M.w) = 0 := by rw [hc, w0, map_zero]
  have hw : Bd 1 (hat M.ι (C ω * logS) M.w) := bd_of_equation M.W h1 h2 h3 h4 h6 hu cu cw g0
  have sh := shift_aeval hζ ⟨1, hu⟩ ⟨1, hw⟩
  have eu : constantCoeff (hat M.ι (C ω * logS) (fun z => M.u (z + p))) =
      constantCoeff (shiftS ζ (hat M.ι (C ω * logS) M.u)) := by
    rw [hc, Shift.constantCoeff_shiftS, hev, zero_add]
  refine ode_unique q _ _ _ _ _ _ f1 f2 ?_ ?_ eu ?_
  · rw [← (sh _).2, ← g1, Shift.DT_shiftS hζ ⟨1, hu⟩]
  · rw [← (sh _).2, ← g2, Shift.DT_shiftS hζ ⟨1, hw⟩]
  · have e1 := constantCoeff_equation M.W f0
    have e2 := constantCoeff_equation M.W
      (U := shiftS ζ (hat M.ι (C ω * logS) M.u)) (V := shiftS ζ (hat M.ι (C ω * logS) M.w))
      (by rw [← (sh _).2, ← g0])
    rw [← eu] at e2
    refine solution_unique h1 h2 h3 h4 h6 ?_ ?_ (norm_constantCoeff_shift_lt hζ hw cw) e1 e2
    · rw [hc, zero_add]; exact hup
    · rw [hc, zero_add]; exact hwp
end GlobalTheory.MomOne.SmallTranslate
