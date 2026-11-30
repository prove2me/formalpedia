-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.GMod.IsGr.eventually_gr_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:56:46.526654+00:00
-- url     : https://prove2.me/submissions/6caa0bd6-e353-4ead-9774-274d11669e80

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_dd.hex_2b.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleFin
import Theorems.hex_85.hex_25.Thm_Formalism_MainNotions_V_Pf_V2_Calc_Std_mem_irr_pow
import Theorems.hex_71.hex_51.Thm_Formalism_MainNotions_V_Pf_V2_Calc_genPiece_le
import Theorems.hex_33.hex_31.Thm_Formalism_MainNotions_V_Pf_V2_Calc_GMod_IsGr_genPiece_eq
import Theorems.hex_94.hex_98.Thm_Formalism_MainNotions_V_Pf_V2_Calc_GMod_IsGr_exists_gens_deg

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
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
variable {𝒜 : Deg k → Submodule B R}
namespace Formalism.MainNotions.V.Pf.V2.Calc
namespace GMod.IsGr
theorem _root_.solution [IsLocalRing B] (h : Std 𝒜) (h𝒜 : ⨆ d, 𝒜 d = ⊤)
    {F : GMod B R k} (hF : F.IsGr 𝒜) (N : ℕ) :
    ∀ᶠ m in atTop, ∀ y ∈ F.gr m, y ∈ (Irr 𝒜 ^ N • (⊤ : Submodule R F.M)) := by
  obtain ⟨T, dg, hdg, hspan⟩ := hF.exists_gens_deg
  have hev : ∀ᶠ m in atTop, ∀ x ∈ T, dg x + (fun _ => (N : ℤ)) ≤ m :=
    (Filter.eventually_all_finset T).2 fun x _ => eventually_ge_atTop _
  filter_upwards [hev] with m hm
  have hle : genPiece 𝒜 F T dg m ≤ (Irr 𝒜 ^ N • (⊤ : Submodule R F.M)).restrictScalars B := by
    refine genPiece_le fun x hx a ha => ?_
    have ha' : a ∈ Irr 𝒜 ^ N := by
      refine h.mem_irr_pow N _ (fun i => ?_) ha
      have := hm x hx i
      simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
      omega
    rw [Submodule.restrictScalars_mem]
    exact Submodule.smul_mem_smul ha' Submodule.mem_top
  intro y hy
  rw [← hF.genPiece_eq h𝒜 hdg hspan m] at hy
  exact hle hy
end GMod.IsGr
end Formalism.MainNotions.V.Pf.V2.Calc
