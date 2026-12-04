-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.TC.den_dvd_Lam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:15:27.503627+00:00
-- url     : https://prove2.me/submissions/20620e12-d53c-446a-8f9c-1f87b04fcd41

import Definitions.hex_80.hex_aa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_Pi0MemADelta
import Definitions.hex_4c.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ImportsBis
import Definitions.hex_f8.hex_c0.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SaturationFractionModule
import Definitions.hex_c1.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_GammaPi0EqPi0MulUnit
import Definitions.hex_e2.hex_1e.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_IsUnitPi0InEE
import Theorems.hex_a8.hex_96.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TC_prod_range_ite
import Theorems.hex_3a.hex_74.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TC_up_le_Hs
import Theorems.hex_49.hex_be.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_ps_mem
import Theorems.hex_ea.hex_8a.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA_ps_mem__ea8afa


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.TC
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.TC
theorem _root_.solution (A : ArcP n) (hA : A.OK) {c : ZMod n} (hc : c ∈ A.cuts) (Si : Finset ℕ)
    (hSi : ∀ s ∈ Si, s < A.len c ∧ ∃ bs, A.ty (c - (s : ZMod n)) = Formalism.MainNotions.LocalTheoryWindows.LT.up bs) (m : ℕ → ℕ)
    (hm : ∀ s ∈ Si, ∀ bs, A.ty (c - (s : ZMod n)) = Formalism.MainNotions.LocalTheoryWindows.LT.up bs → m s = bs) :
    ∃ R ∈ W.AΔ, abelian₂ W A c (A.len c) = (∏ s ∈ Si, ps W s ^ m s) * R := by
  have hsub : Si ⊆ Finset.range (A.len c) := fun s hs => Finset.mem_range.2 (hSi s hs).1
  have hle : ∀ s ∈ Finset.range (A.len c), (if s ∈ Si then m s else 0) ≤ A.Hs c (A.len c) s := by
    intro s hs
    split_ifs with h
    · obtain ⟨hlt, bs, hbs⟩ := (hSi s h)
      rw [hm s h bs hbs]
      exact up_le_Hs A hA hc hlt hbs
    · exact Nat.zero_le _
  have hps : ∀ s, ps W s ∈ W.AΔ := fun s => by
    first
    | exact TypesA.ps_mem W s
    | exact TypesA.ps_mem s
  refine ⟨∏ s ∈ Finset.range (A.len c), ps W s ^ (A.Hs c (A.len c) s - (if s ∈ Si then m s else 0)),
    prod_mem fun s _ => pow_mem (hps s) _, ?_⟩
  rw [← prod_range_ite W (A.len c) Si hsub m, ← Finset.prod_mul_distrib]
  unfold abelian₂
  refine Finset.prod_congr rfl fun s hs => ?_
  rw [← pow_add, Nat.add_sub_cancel' (hle s hs)]
end Formalism.MainNotions.N.FrobeniusPowerSeries.TC
