-- Prove2me | solution 1 for GlobalTheory.GoodDepth.placeTie_of_pins
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:19:27.799791+00:00
-- url     : https://prove2.me/submissions/fbf41687-310e-4126-be39-b82cdb6c08ea

import Mathlib
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmQuadraticFormEqAlternatingForm
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConjCmHostRootNeSelf
import Definitions.hex_54.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RealPlaceLabelBijectiveCardEqF
import Definitions.hex_0d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NotDvdDiscrHost
import Definitions.hex_e6.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ComapLiesOver
import Definitions.hex_d7.hex_39.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RealPlacesMatchCmTypeFrobeniusOfParameters
import Theorems.hex_a7.hex_2d.Thm_Formalism_FrobeniusOrbits_galE_injective
import Theorems.hex_f1.hex_a7.Thm_Formalism_FrobeniusOrbits_hostE_isGalois
import Theorems.hex_15.hex_ec.Thm_Formalism_HC_HostAx_galE_injective
import Theorems.hex_72.hex_cf.Thm_Formalism_HC_HostAx_galE_mul
import Theorems.hex_61.hex_7d.Thm_Formalism_HC_HostAx_hostE_isGalois
import Theorems.hex_59.hex_9d.Thm_GlobalTheory_FrobPlace_frob_place
import Theorems.hex_bc.hex_0a.Thm_GlobalTheory_GoodDepth_not_dvd_discr_host
import Theorems.hex_99.hex_d9.Thm_GlobalTheory_LeafCompare_exists_tau
import Theorems.hex_64.hex_29.Thm_GlobalTheory_LeafCompare_tauEmb_inj
import Theorems.hex_bf.hex_78.Thm_GlobalTheory_RunDepth_plOf_bijective_card


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.GoodDepth
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.DIV Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.FormalSeriesBounds GlobalTheory.GoodDepth GlobalTheory.RunDepth
namespace GlobalTheory.GoodDepth
theorem _root_.solution : ∀ (D : D7) (L : SizeData₂ D) (T : Core D), T.Q.Pins →
    PlaceTie (numOf D L) T.Q.c (fun z => DV.tauEmb D (plOf D z)) := by
  intro D L T hp
  have hh := hp.1
  refine ⟨?_, ?_, hh.1, D.host.hostE_isGalois, ?_, ?_, ?_⟩
  · intro z z' h
    exact (plOf_bijective_card D).1.1 (GlobalTheory.LeafCompare.tauEmb_inj h)
  · intro τ
    constructor
    · intro hτ
      obtain ⟨t, ht⟩ := GlobalTheory.LeafCompare.exists_tau T.Q hh τ hτ
      obtain ⟨z, hz⟩ := (plOf_bijective_card D).1.2 t
      exact ⟨z, by rw [ht, ← hz]⟩
    · rintro ⟨z, rfl⟩
      exact hh.2.2.2 _
  · intro σ τ
    exact D.host.galE_injective (by
      rw [D.host.galE_mul, D.host.galE_mul, mul_comm])
  · intro p hp h2 hq hd
    exact GlobalTheory.GoodDepth.not_dvd_discr_host D.R D.host p hp h2 hq hd
  · intro la hla z x
    exact GlobalTheory.FrobPlace.frob_place D L T.Q.H _ T.Q.c la hla z x
end GlobalTheory.GoodDepth
