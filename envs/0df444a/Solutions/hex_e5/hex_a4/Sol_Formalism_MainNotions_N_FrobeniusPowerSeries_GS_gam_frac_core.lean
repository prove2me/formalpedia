-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.GS.gam_frac_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:22:27.942823+00:00
-- url     : https://prove2.me/submissions/2d9e2df0-cabc-436c-85b0-1d8abae580b3

import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_70.hex_c3.Def_Formalism_SharpRestriction_LevelLetterCocycles_ConstantCoeffAlgHom
import Definitions.hex_c1.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_GammaPi0EqPi0MulUnit
import Theorems.hex_cb.hex_63.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS__A_mem_36180636ef9b
import Theorems.hex_1f.hex_8a.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_qA_mem
import Theorems.hex_34.hex_cd.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS__A_letE_a31227fbc73d
import Theorems.hex_8b.hex_1b.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS__E___709e57e935e1
import Theorems.hex_78.hex_f4.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_gam_A_core
import Theorems.hex_2a.hex_46.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_mem_invariants_of_mem_S1
import Theorems.hex_b6.hex_97.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_ps__92bb9ff18d39
import Theorems.hex_d2.hex_7f.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS___prod_fb8761bbec19
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
theorem _root_.solution (hR : RD W) (a : ZMod n) (e : ℕ) (α : ℕ → ℤ) (f : W.EE)
    (hf : InId W a e α f) :
    InId W a e α (W.γE W.gam f) ∧
      InFr W a (W.π₀ * ∏ s ∈ Finset.range e, ps W s ^ (α s).toNat)
        (∏ s ∈ Finset.range e, ps W s ^ (-(α s)).toNat) (W.γE W.gam f - f) := by
  obtain ⟨u, hu, hfu⟩ := hf
  choose r hr r' hr' hrr hγ using psγ hR
  set num := ∏ s ∈ Finset.range e, ps W s ^ (α s).toNat with hnum
  set den := ∏ s ∈ Finset.range e, ps W s ^ (-(α s)).toNat with hden
  set R := ∏ s ∈ Finset.range e, r s ^ (α s).toNat with hRdef
  set Rd := ∏ s ∈ Finset.range e, r s ^ (-(α s)).toNat with hRddef
  set Rd' := ∏ s ∈ Finset.range e, r' s ^ (-(α s)).toNat with hRd'def
  have hRS : R ∈ S1 W := Submonoid.prod_mem _ fun s _ => Submonoid.pow_mem _ (hr s) _
  have hRd'S : Rd' ∈ S1 W := Submonoid.prod_mem _ fun s _ => Submonoid.pow_mem _ (hr' s) _
  have hRdd : Rd * Rd' = 1 := by
    rw [hRddef, hRd'def, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun s _ => by rw [← mul_pow, hrr, one_pow]
  have hγn : W.γA W.gam num = R * num := γ_prod r hγ e _
  have hγd : W.γA W.gam den = Rd * den := γ_prod r hγ e _
  have h1 : algebraMap (LetA O n) W.EE (W.γA W.gam den) * W.γE W.gam f =
      algebraMap (LetA O n) W.EE (W.γA W.gam (letE a * num * u)) := by
    rw [← γE_ι, ← γE_ι, ← map_mul, hfu]
  have e1 : W.γA W.gam (letE a * num * u) = letE a * (R * num) * W.γA W.gam u := by
    rw [map_mul, map_mul, γA_letE, hγn]
  rw [e1, hγd] at h1
  have key : algebraMap (LetA O n) W.EE den * W.γE W.gam f =
      algebraMap (LetA O n) W.EE (letE a * num * (Rd' * R * W.γA W.gam u)) := by
    calc algebraMap (LetA O n) W.EE den * W.γE W.gam f
        = algebraMap (LetA O n) W.EE (Rd' * Rd) * (algebraMap (LetA O n) W.EE den * W.γE W.gam f) := by
          rw [mul_comm Rd' Rd, hRdd, map_one, one_mul]
      _ = algebraMap (LetA O n) W.EE Rd' *
            (algebraMap (LetA O n) W.EE (Rd * den) * W.γE W.gam f) := by
          rw [map_mul, map_mul]; ring
      _ = algebraMap (LetA O n) W.EE Rd' * algebraMap (LetA O n) W.EE (letE a * (R * num) * W.γA W.gam u) := by
          rw [h1]
      _ = _ := by rw [← map_mul]; congr 1; ring
  obtain ⟨y, hy, hyR⟩ : Rd' * R ∈ S1 W := (S1 W).mul_mem hRd'S hRS
  obtain ⟨g, hg, hgu⟩ := gam_A_core hR hu
  have hγu := γA_mem W W.gam hu
  refine ⟨⟨Rd' * R * W.γA W.gam u, W.AΔ.mul_mem (mem_invariants_of_mem_S1 W ((S1 W).mul_mem hRd'S hRS)) hγu, key⟩,
    ⟨qA W * g + y * W.γA W.gam u, W.AΔ.add_mem (W.AΔ.mul_mem (qA_mem W) hg) (W.AΔ.mul_mem hy hγu), ?_⟩⟩
  rw [mul_sub, key, hfu, ← map_sub]
  congr 1
  rw [hyR]
  linear_combination (letE a * num) * hgu
end Formalism.MainNotions.N.FrobeniusPowerSeries.GS
