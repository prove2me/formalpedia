-- Prove2me | solution 2 for GlobalTheory.NL.CokerFin.coker_killed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:00:54.534269+00:00
-- url     : https://prove2.me/submissions/0d324cee-f37f-4214-bf32-d4f63ee2617f

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_78.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSatMOfSmul
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachModuleUniquenessCharacterisationStatement
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Definitions.hex_e3.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlatWachLetterRingCompletionOfDenseSaturatedStatement
import Definitions.hex_95.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachSaturationImageFreeAndSpansStatement
import Definitions.hex_bc.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachSaturationGammaStableAndSubOneMemPiSmulStatement
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachSaturationFrobeniusMemUpToQPowerStatement
import Definitions.hex_2f.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachSaturationQPowerMemFrobeniusSpanStatement
import Definitions.hex_15.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachNCokernelKilledByPower
import Theorems.hex_e8.hex_2e.Thm_GlobalTheory_Cyc_FontW_finite_OL
import Theorems.hex_eb.hex_ad.Thm_GlobalTheory_EtaleExact_finite_OL
import Theorems.hex_5c.hex_66.Thm_GlobalTheory_Fon_EE_dense
import Theorems.hex_f6.hex_c3.Thm_GlobalTheory_Fon_EE_sat
import Theorems.hex_ca.hex_5e.Thm_GlobalTheory_NL_Coker_uniform
import Theorems.hex_ab.hex_7f.Thm_GlobalTheory_NL_InvX_uniform
import Theorems.hex_23.hex_6b.Thm_GlobalTheory_T_flat_wachLetterRing_completion_of_dense_saturated
import Theorems.hex_52.hex_03.Thm_GlobalTheory_T_saturation_gamma_stable_of_good
import Theorems.hex_04.hex_75.Thm_GlobalTheory_T_wachModule_uniqueness_characterisation
import Theorems.hex_cb.hex_7c.Thm_GlobalTheory_T_wachSaturation_Q_power_mem_frobenius_span
import Theorems.hex_cf.hex_77.Thm_GlobalTheory_T_wachSaturation_frobenius_mem_up_to_Q_power
import Theorems.hex_e2.hex_66.Thm_GlobalTheory_T_wachSaturation_image_free_and_spans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.CokerFin
set_option maxHeartbeats 1000000
namespace GlobalTheory.NL.CokerFin
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; let E := ((F l).E K s LL h).tie; let C := Cm l; ∀ (T₀ T₁ T₂ : Lt K LL) (ι : LatHom T₀.L T₁.L) (π : LatHom T₁.L T₂.L), IsCrys ((D.loc l).PD K) T₀.ρ → IsCrys ((D.loc l).PD K) T₁.ρ → IsCrys ((D.loc l).PD K) T₂.ρ → IsSESLat (Qp := ℚ_[l]) ι π → ∃ c : ℕ, ∀ z ∈ W.N T₂, (∃ y ∈ W.N T₁, W.map π y = ((l : ℕ) : AA K LL) ^ c • z) ∧ ∃ y ∈ W.N T₁, W.map π y = (letπ : AA K LL) ^ c • z := by
  intro D HW F Cm l _ K s LL h W E C T₀ T₁ T₂ ι π h0 h1 h2 hs
  have hP : WachCharacterisationLattice W := GlobalTheory.T.wachModule_uniqueness_characterisation D HW F l K s LL h
  have hp10 : p10 W T₂ := hP T₂ h2
  haveI := GlobalTheory.EtaleExact.finite_OL LL
  haveI : IsNoetherianRing ↥(OL LL) := IsNoetherianRing.of_finite ℤ_[l] ↥(OL LL)
  haveI := ((D.loc l).PD K).finK₀
  haveI : NeZero (Module.finrank ℚ_[l] ↥(K0 K)) := ⟨Module.finrank_pos.ne'⟩
  have hfl : Module.Flat (AA K LL) W.EE :=
    GlobalTheory.T.flat_wachLetterRing_completion_of_dense_saturated ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K)) ((D.loc l).PD K).p W.EE W.EE_π
      W.EE_complete W.EE_dense W.EE_sat
  obtain ⟨hfree, hbc⟩ := GlobalTheory.T.wachSaturation_image_free_and_spans D HW F l K s LL h T₀ T₁ T₂ ι π h0 h1 h2 hs hfl
  obtain ⟨hg1, hg2⟩ := GlobalTheory.T.saturation_gamma_stable_of_good D HW F l K s LL h T₁ T₂ π h1 h2
  have hS := hp10 _ hfree hbc hg1 hg2 (GlobalTheory.T.wachSaturation_frobenius_mem_up_to_Q_power D HW F l K s LL h T₁ T₂ π h1 h2)
    (GlobalTheory.T.wachSaturation_Q_power_mem_frobenius_span D HW F l K s LL h T₁ T₂ π h1 h2 hfree hbc)
  obtain ⟨c, hc⟩ := GlobalTheory.NL.Coker.uniform (W.N_fg T₂) hS.ge
  refine ⟨c, fun z hz => ?_⟩
  obtain ⟨⟨y, hy, e1⟩, ⟨y', hy', e2⟩⟩ := hc z hz
  exact ⟨⟨y, hy, e1⟩, ⟨y', hy', e2⟩⟩
end GlobalTheory.NL.CokerFin
