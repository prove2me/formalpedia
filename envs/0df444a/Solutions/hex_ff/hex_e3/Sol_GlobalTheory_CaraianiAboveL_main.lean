-- Prove2me | solution 1 for GlobalTheory.CaraianiAboveL.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:12:08.793676+00:00
-- url     : https://prove2.me/submissions/9bbbe943-2a69-4072-876e-1eda4a7df084

import Mathlib
import Definitions.hex_38.hex_25.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__CaraianiLocalGlobal_db56e28909825885
import Definitions.hex_a2.hex_ea.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__LocalGlobalAboveL_e35a00980d07d265
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_fa.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SemisimpleConjOfTraceEqualStatement
import Definitions.hex_b4.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilTraceEqOfSameWdStatement
import Definitions.hex_0e.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FontaineParameterInvariantUnderConjugationStatement
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalGlobalAboveL
import Theorems.hex_3f.hex_bb.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_away
import Theorems.hex_d9.hex_11.Thm_Formalism_MainNotions_N_K_Norm_IsConjM_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_1a.hex_ab.Thm_GlobalTheory_CuspRep_LocEx_exists_isLocComp
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f6.hex_30.Thm_GlobalTheory_T_fontaineParameter_invariant_under_conjugation
import Theorems.hex_4a.hex_25.Thm_GlobalTheory_T_semisimple_conj_of_trace_equal
import Theorems.hex_14.hex_08.Thm_GlobalTheory_T_weil_trace_eq_of_same_wd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CaraianiAboveL
namespace GlobalTheory.CaraianiAboveL
theorem _root_.solution : GlobalTheory.Published.AutomorphicFormsFiniteGL → GlobalTheory.Published.LocalLanglandsGL → GlobalTheory.Published.CaraianiLocalGlobal →
    GlobalTheory.Published.LocalGlobalAboveL := by
  intro hF hL hC E Ω _ _ _ _ _ _ l _ ι a ha π hc hcoh r wt HT hG P AI hT w A h O _ _ _ Bw hj σ hσ rc hrc
  obtain ⟨R, hRc, hRs, hRaway, hRabove⟩ := hC E Ω l ι a ha π hc hcoh
  have htr : ∀ (w' : HeightOneSpectrum (𝓞 E)), ((l : ℕ) : 𝓞 E) ∉ w'.asIdeal → ∀ (A' : ValuationSubring Ω)
      (h' : IsPlaceOver A' w') (τ : Weil h'), (R (τ : G E Ω)).val.trace = (r (τ : G E Ω)).val.trace := by
    intro w' hl A' h' τ
    obtain ⟨rc', hrc', -⟩ := hL.1 E Ω A' w' h'
    obtain ⟨σ', hσ', -⟩ := LocEx.exists_isLocComp hF E a π w'
    exact GlobalTheory.T.weil_trace_eq_of_same_wd E Ω l ι a R r w' A' h' (rc' (algNorm σ')) hl (hRaway w' hl A' h' rc' hrc' σ' hσ')
      (hG.away w' hl A' h' rc' hrc' σ' hσ') τ
  obtain ⟨p, hp⟩ := GlobalTheory.T.semisimple_conj_of_trace_equal E Ω l a R r hRc hG.cont hRs hG.ss htr
  obtain ⟨hpst, hR⟩ := hRabove P AI hT w A h O Bw hj
  have hwd := GlobalTheory.T.fontaineParameter_invariant_under_conjugation E Ω l ι a P AI hT w A h O Bw hj (R.comp (Dec (F := E) A).subtype)
    (r.comp (Dec (F := E) A).subtype) p (fun g => hp g) hpst
  rw [hwd.2]
  exact hR σ hσ rc hrc
end GlobalTheory.CaraianiAboveL
