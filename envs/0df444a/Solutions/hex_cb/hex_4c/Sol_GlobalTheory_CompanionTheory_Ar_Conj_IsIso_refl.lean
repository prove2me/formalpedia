-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Conj.IsIso.refl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:09:08.236746+00:00
-- url     : https://prove2.me/submissions/c2386e4a-bbb7-44ea-b8a7-654593c42e4d

import Mathlib
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_21.hex_f5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasSubstEv
import Definitions.hex_7e.hex_bb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_BetaInt
import Definitions.hex_c8.hex_ad.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_HStable
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_CoeffSyGauge
import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Theorems.hex_04.hex_00.Thm_GlobalTheory_CompanionTheory_Ar_Conj_ev_pt_self
import Theorems.hex_94.hex_fa.Thm_GlobalTheory_CompanionTheory_Ar_Conj_germ_comp1_zero_point_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Conj
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv
variable {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O]
namespace GlobalTheory.CompanionTheory.Ar.Conj
namespace IsIso
theorem _root_.solution (B : FB R d O) : IsIso B B (pt R d 0) (pt R d 0) 1 := by
  have hc : ∀ {n : ℕ} (j : Fin n) (i : Fin d), constantCoeff (pt R d j i) = 0 := fun j i => by simp [pt]
  have e2 : ∀ f : PS R 2 d, ev (n := 2) ![pt R d 0, pt R d 1] f = f :=
    ev_pt_self _ fun j => by fin_cases j <;> rfl
  have e3 : ∀ f : PS R 3 d, ev (n := 3) ![pt R d 0, pt R d 1, pt R d 2] f = f :=
    ev_pt_self _ fun j => by fin_cases j <;> rfl
  refine ⟨hc _, hc _, germ_comp1_zero_point_left _ (hc _), germ_comp1_zero_point_left _ (hc _), ⟨ev_one _, ev_one _⟩, ?_, fun a => ?_,
    ?_, ?_, ?_, fun a => ?_⟩
  · rw [germ_comp1_zero_point_left _ (hc _), germ_comp1_zero_point_left _ (hc _), germ_comp1_zero_point_left]
    intro i
    change constantCoeff (ev _ _) = 0
    rw [e2, B.G.const]
  · rw [germ_comp1_zero_point_left _ (B.A.const a)]
    funext i
    exact (ev_pt_self _ (fun j => by fin_cases j; rfl) _).symm
  all_goals simp [germ_comp1_zero_point_left _ (hc _), e2, e3]
end IsIso
end GlobalTheory.CompanionTheory.Ar.Conj
