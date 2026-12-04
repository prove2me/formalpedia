-- Prove2me | solution 1 for GlobalTheory.FullRankCoinv.mem_augRk_of_fibre_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:22:03.693379+00:00
-- url     : https://prove2.me/submissions/75e63c42-ac8b-479d-9c82-3b05aa01f2e3

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_08.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastColsVal
import Definitions.hex_b8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableFullRankZetaStatement
import Definitions.hex_f6.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClopenUnitMinorSetStatement
import Definitions.hex_07.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankEqOfUnitMinorStatement
import Definitions.hex_d1.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralGroupOfUnitMinorStableStatement
import Definitions.hex_41.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitMinorStableIntegralGroupStatement
import Definitions.hex_7a.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitMinorTranslateStatement
import Definitions.hex_2d.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankNormalFormOrbitStatement
import Definitions.hex_82.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpenCoverFiniteTranslatesSupportStatement
import Definitions.hex_1f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClopenIntegrabilityFullRankOrbitStatement
import Definitions.hex_94.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothCharacterOrbitalIntegralStableStatement
import Definitions.hex_75.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankZetaKernel
import Theorems.hex_c0.hex_a5.Thm_GlobalTheory_T_clopen_integrability_full_rank_orbit
import Theorems.hex_a2.hex_02.Thm_GlobalTheory_T_exists_unit_minor_translate
import Theorems.hex_62.hex_5d.Thm_GlobalTheory_T_full_rank_normal_form_orbit
import Theorems.hex_15.hex_88.Thm_GlobalTheory_T_integrable_full_rank_zeta
import Theorems.hex_13.hex_9c.Thm_GlobalTheory_T_integral_group_of_unit_minor_stable
import Theorems.hex_78.hex_3f.Thm_GlobalTheory_T_isClopen_unit_minor_set
import Theorems.hex_43.hex_be.Thm_GlobalTheory_T_open_cover_finite_translates_support
import Theorems.hex_64.hex_21.Thm_GlobalTheory_T_rank_eq_of_unit_minor
import Theorems.hex_b5.hex_fa.Thm_GlobalTheory_T_smooth_character_orbital_integral_stable
import Theorems.hex_cf.hex_52.Thm_GlobalTheory_T_unit_minor_stable_integral_group
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.SplitFlip
open scoped Matrix
open GlobalTheory GlobalTheory.FullRankCoinv
namespace GlobalTheory.FullRankCoinv
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [MeasurableSpace k] [BorelSpace k] (n d : ℕ) (ν : kˣ →* ℂˣ), n ≤ d → GlobalTheory.SmGL.IsSmoothChar ν →
    ∀ Ψ ∈ GlobalTheory.FullRankCoinv.fullRk k n d,
    (∀ h : GL (Fin d) k, smallF (haarVol (GlobalTheory.SplitWeil.KO k (Fin n))) ν Ψ (GlobalTheory.FullRankCoinv.Y0 k n d * h.val) = 0) →
      Ψ ∈ GlobalTheory.FullRankCoinv.augRk n d ν := by
  intro k _ _ _ _ _ _ n d ν hnd hν Ψ hΨ hT
  have hT' : ∀ Y : Matrix (Fin n) (Fin d) k, Y.rank = n →
      smallF (haarVol (GlobalTheory.SplitWeil.KO k (Fin n))) ν Ψ Y = 0 := fun Y hY => by
    obtain ⟨h, rfl⟩ := GlobalTheory.T.full_rank_normal_form_orbit k n d hnd Y hY
    exact hT h
  obtain ⟨s, hs⟩ := GlobalTheory.T.open_cover_finite_translates_support k n d _ (GlobalTheory.T.isClopen_unit_minor_set k n d).isOpen (GlobalTheory.T.exists_unit_minor_translate k n d) Ψ hΨ
  obtain ⟨Φ, hΦ, hS, hdiff, hF⟩ := GlobalTheory.T.clopen_integrability_full_rank_orbit k n d ν _ (GlobalTheory.T.isClopen_unit_minor_set k n d)
    (fun Φ hΦ Y => GlobalTheory.T.integrable_full_rank_zeta k n d ν hν Φ hΦ Y) s Ψ hΨ hs
  have hA := GlobalTheory.T.smooth_character_orbital_integral_stable k n d ν hν _ (GlobalTheory.T.integral_group_of_unit_minor_stable k n d) (fun E hE Y hY => GlobalTheory.T.unit_minor_stable_integral_group k n d E Y hE hY) Φ hΦ hS
    (fun Y hY => by rw [hF]; exact hT' Y (GlobalTheory.T.rank_eq_of_unit_minor k n d Y hY))
  have e : Ψ = (Ψ - Φ) + Φ := by abel
  rw [e]; exact add_mem hdiff hA
end GlobalTheory.FullRankCoinv
