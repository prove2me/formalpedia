-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.LocJacTyp.Sd.sdNorm_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T06:51:11.634206+00:00
-- url     : https://prove2.me/submissions/a0cf7eda-f847-4509-9fa6-7067458d3f6a

import Mathlib
import Definitions.hex_7a.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_IsCompactDbox
import Definitions.hex_9b.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_SdNormHolds
import Theorems.hex_b3.hex_dc.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_real_box
import Theorems.hex_2d.hex_fe.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_conductor_isCompact
import Theorems.hex_fb.hex_b2.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_conductor_isOpen
import Theorems.hex_26.hex_01.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_exists_sd
import Theorems.hex_40.hex_bb.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_isCompact_dbox
import Theorems.hex_7a.hex_1f.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_isCompact_oev
import Theorems.hex_2b.hex_5b.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_isOpen_dbox
import Theorems.hex_33.hex_2a.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_isOpen_oev
import Theorems.hex_9c.hex_9f.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_no_sd_noKer
import Theorems.hex_72.hex_11.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_no_sd_triv
import Theorems.hex_72.hex_12.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_sdE_eq
import Theorems.hex_f9.hex_df.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_sd_test
import Theorems.hex_6c.hex_e2.Thm_PI_VolStabSW_HasDens_le
import Theorems.hex_b7.hex_86.Thm_PI_VolStabSW_locallyCompact_Fv
import Theorems.hex_ff.hex_7a.Thm_PI_VolStabSW_secondCountable_Fv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.LocJacTyp PI.UnitaryGroupMassFormula.LocJacTyp.Sd
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory NumberField IsDedekindDomain Topology Filter PI.LocJacTyp
open PI.VolStabSW.SdUniqW
open scoped TensorProduct
attribute [local instance] PI.VolStabSW.secondCountable_Fv PI.VolStabSW.locallyCompact_Fv finDim
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F)) (ψ : AddChar (AF F) ℂ)
namespace PI.UnitaryGroupMassFormula.LocJacTyp.Sd
theorem _root_.solution : SdNorm (E := E) ψ v := by
  by_cases hK : OpenKer v ψ
  · by_cases hnt : ∃ r, psiV F ψ v r ≠ 1
    · right
      set lam : Measure (Fv F v ⊗[F] E) := Measure.addHaar
      set a : ℝ := lam.real (OEv (E := E) v)
      set d : ℝ := lam.real (D1 (E := E) v ψ)
      have ha : 0 < a := ENNReal.toReal_pos
        ((isOpen_oev (E := E) v).measure_ne_zero lam ⟨0, oev_zero (E := E) v⟩) (isCompact_oev (E := E) v).measure_lt_top.ne
      have hd : 0 < d := ENNReal.toReal_pos
        ((conductor_isOpen (E := E) v ψ hK).measure_ne_zero lam ⟨0, diagonal_phase_first_vector (E := E) v ψ⟩)
        (conductor_isCompact (E := E) v ψ hK hnt).measure_lt_top.ne
      refine ⟨Real.sqrt (a / d), Real.sqrt_pos.2 (div_pos ha hd), fun ι _ => ?_⟩
      have hex := exists_sd (E := E) v ψ hK hnt ι
      have hs : sdE (E := E) ψ v ι = hex.choose := by
        rw [sdE_eq, dif_pos hex]
      have hμ := hex.choose_spec
      have := hμ.1
      refine ⟨by rw [hs]; exact hμ.1, ?_⟩
      rw [hs]
      obtain ⟨s, hsμ⟩ : ∃ s : NNReal, hex.choose = s • Measure.pi (fun _ : ι => lam) :=
        ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
      have h1 := sd_test (E := E) v ψ ι hex.choose hμ (isOpen_dbox (E := E) v ψ hK ι).measurableSet
        (isCompact_dbox (E := E) v ψ hK hnt ι).measure_lt_top
      have hO : hex.choose.real (Obox (E := E) v ι) = (s : ℝ) * a ^ Fintype.card ι := by
        rw [Measure.real, hsμ, Obox, real_box]; rfl
      have hD : hex.choose.real (Dbox (E := E) v ψ ι) = (s : ℝ) * d ^ Fintype.card ι := by
        rw [Measure.real, hsμ, Dbox, real_box]; rfl
      rw [hO, hD] at h1
      show (hex.choose (Obox (E := E) v ι)).toReal = _
      rw [← Measure.real, hO]
      have hsq : ((s : ℝ) * a ^ Fintype.card ι) ^ 2 = (Real.sqrt (a / d) ^ Fintype.card ι) ^ 2 := by
        rw [← pow_mul, mul_comm _ 2, pow_mul, Real.sq_sqrt (div_pos ha hd).le, div_pow]
        have hdn : d ^ Fintype.card ι ≠ 0 := pow_ne_zero _ hd.ne'
        rw [eq_div_iff hdn]
        linear_combination (a ^ Fintype.card ι) * h1
      exact (pow_left_inj₀ (mul_nonneg s.2 (pow_nonneg ha.le _))
        (pow_nonneg (Real.sqrt_nonneg _) _) two_ne_zero).1 hsq
    · left
      push Not at hnt
      intro ι _ _
      rw [sdE_eq, dif_neg (no_sd_triv (E := E) v ψ ι hnt)]
  · left
    intro ι _ _
    rw [sdE_eq, dif_neg (no_sd_noKer (E := E) v ψ ι hK)]
end PI.UnitaryGroupMassFormula.LocJacTyp.Sd
