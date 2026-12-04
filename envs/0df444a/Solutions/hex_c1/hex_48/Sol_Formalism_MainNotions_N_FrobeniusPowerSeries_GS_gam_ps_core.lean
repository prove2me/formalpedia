-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.GS.gam_ps_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:31:07.15438+00:00
-- url     : https://prove2.me/submissions/f5e7196a-25da-4180-a114-090b468bfeb0

import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_70.hex_c3.Def_Formalism_SharpRestriction_LevelLetterCocycles_ConstantCoeffAlgHom
import Definitions.hex_c1.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_GammaPi0EqPi0MulUnit
import Theorems.hex_42.hex_56.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS__pow__A_688e118f6205
import Theorems.hex_bf.hex_b7.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS__pow_mem_5da806aa3c9a
import Theorems.hex_5a.hex_18.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_quot_mem
import Theorems.hex_24.hex_da.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_isUnit___qA_3176873f1f0d
import Theorems.hex_58.hex_1b.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS___qA_mem_6e408e7290b1
import Theorems.hex_fd.hex_cd.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_gamma_pi0_eq_pi0_mul_unit
import Theorems.hex_77.hex_f2.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS__pow____1c02afe66a70
import Theorems.hex_90.hex_7b.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS__qA_398990d6c09b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.GS
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)
variable {W}
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.GS
theorem _root_.solution (hR : RD W) (s : ℕ) (hs : 1 ≤ s) :
    ∃ g ∈ W.AΔ, W.γA W.gam (ps W s) = ps W s * (1 + W.π₀ * qA W * g) := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  obtain ⟨w, hwΔ, hw⟩ := gamma_pi0_eq_pi0_mul_unit hR
  obtain ⟨h, hh⟩ := φpow_π₀ hR t
  have hγ : W.γA W.gam (ps W (t + 1)) =
      ps W (t + 1) * (1 + (W.φA ^ (t + 1)) (w : LetA O n) * (W.φA ^ (t + 1)) W.π₀) := by
    show W.γA W.gam ((W.φA ^ (t + 1)) (qA W)) = (W.φA ^ (t + 1)) (qA W) * _
    rw [← φpow_γA, γqA hw, map_mul, map_add, map_one, map_mul]
  refine ⟨(W.φA ^ (t + 1)) (w : LetA O n) * h, quot_mem W π₀qA_mem (isUnit_π₀qA hR) ?_, ?_⟩
  · have : W.π₀ * qA W * ((W.φA ^ (t + 1)) (w : LetA O n) * h) =
        (W.φA ^ (t + 1)) (w : LetA O n) * (W.φA ^ (t + 1)) W.π₀ := by rw [hh]; ring
    rw [this]
    exact W.AΔ.mul_mem (φpow_mem W _ hwΔ) (φpow_mem W _ (π₀_mem W))
  · rw [hγ, hh]; ring
end Formalism.MainNotions.N.FrobeniusPowerSeries.GS
