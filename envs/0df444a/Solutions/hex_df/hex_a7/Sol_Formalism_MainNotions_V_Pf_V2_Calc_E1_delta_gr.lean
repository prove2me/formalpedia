-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.E1.delta_gr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:20:10.313788+00:00
-- url     : https://prove2.me/submissions/acca94d5-43d4-428c-95b0-ed97cfcd2431

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_37.hex_c5.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerAdditivityExactSequence
import Theorems.hex_19.hex_56.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E1_delta_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open IsLocalRing Filter
open Formalism.MainNotions.V.Pf.V2.Calc.E1
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
variable {F' F F'' : GMod B R k} (S : SES F' F F'') (s : R) (d : Deg k)
namespace Formalism.MainNotions.V.Pf.V2.Calc.E1
theorem _root_.solution (hs : ∀ m, ∀ x ∈ F.gr m, s • x ∈ F.gr (d + m)) :
    ∀ m, ∀ x ∈ (F''.ann s d).gr m, delta S s d x ∈ (F'.quot s).gr m := by
  intro m x hx
  have hx' : (x.1 : F''.M) ∈ F''.gr (m - d) := hx
  rw [S.g_gr] at hx'
  obtain ⟨y, hy, hyx⟩ := hx'
  have hyx' : S.g y = x.1 := hyx
  have h0 : S.g (s • y) = 0 := by
    rw [map_smul, hyx']
    exact x.2
  obtain ⟨z, hz⟩ := (S.exact _).1 h0
  rw [delta_eq S s d x y hyx' z hz]
  refine ⟨z, ?_, rfl⟩
  rw [S.f_gr]
  show S.f z ∈ F.gr m
  rw [hz]
  have := hs (m - d) y hy
  rwa [add_sub_cancel] at this
end Formalism.MainNotions.V.Pf.V2.Calc.E1
