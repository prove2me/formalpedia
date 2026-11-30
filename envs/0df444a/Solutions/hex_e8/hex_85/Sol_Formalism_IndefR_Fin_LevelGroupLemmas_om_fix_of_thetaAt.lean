-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.om_fix_of_thetaAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:21:46.608827+00:00
-- url     : https://prove2.me/submissions/5f154f6c-45fc-4b2f-a9a5-fd020e8ce26d

import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_23.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ActsLinOfSplitLin
import Theorems.hex_20.hex_e3.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_isPlaceModel_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Fin.LevelGroupLemmas
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {χS χT : (AE D)ˣ →* Circle}
    {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)} (hW : IsWeilDatumO ψ S T χS χT om) {e : AE D}
    {Λ : AddSubgroup (WO S T)} {c : ℂ} {f₀ Φ f : WO S T → ℂ}
    (hθ : IsThetaAt ψ (symplO S T) (heisO ψ S T) e Λ c f₀ Φ f)
    (hth : ∀ Tm, IsPlaceModel ψ (symplO S T) (heisO ψ S T) e Λ c f₀ Tm →
      ∀ Φ', IsSBHalf e Λ Φ' → IsThetaFunO ψ S T (Tm Φ')) (p : GA D S × GA D T)
    (hfx : ∀ x : WO S T, (IsHalf e x ∨ IsHalf (cA D e) x) → actO S T p.1 p.2 x = x) (h0 : om p f₀ = f₀) :
    om p f = f := by
  obtain ⟨⟨Tm, hTm⟩, hall⟩ := hθ
  have hf : f = Tm Φ := hall Tm hTm
  have h2 : f = ((om p).comp Tm) Φ := hall _ (isPlaceModel_comp hW hTm (hth Tm hTm) p hfx h0)
  rw [LinearMap.comp_apply, ← hf] at h2
  exact h2.symm
end Formalism.IndefR.Fin.LevelGroupLemmas
