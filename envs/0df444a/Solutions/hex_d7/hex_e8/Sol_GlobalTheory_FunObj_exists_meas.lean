-- Prove2me | solution 1 for GlobalTheory.FunObj.exists_meas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:44:28.174781+00:00
-- url     : https://prove2.me/submissions/00af14dd-dd5c-43ce-a30b-d491a33662ac

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BasePlaceNotMemChiGridBadPlaces
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_e4.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsMeasLevW
import Definitions.hex_f8.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsMeasDef
import Definitions.hex_3b.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NatCastSmulMemHatL
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_1b.hex_1e.Thm_GlobalTheory_FundDomDiscrete_exists_fundDom
import Theorems.hex_0f.hex_91.Thm_GlobalTheory_LevelMeasure_exists_isMeasLevW
import Theorems.hex_7e.hex_48.Thm_GlobalTheory_LevelMeasure_isMinf_unique
import Theorems.hex_44.hex_c0.Thm_GlobalTheory_Mem_DefiniteMeasure_exists_isMeasLevW
import Theorems.hex_ec.hex_21.Thm_GlobalTheory_Mem_DefiniteMeasure_exists_probHaar
import Theorems.hex_cb.hex_8a.Thm_GlobalTheory_MinfMeasure_exists_isMinf
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid Matrix
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.FunObj
theorem _root_.solution (V : HSp D) (hV : V.SigOK) {q : ℕ} (hq : ∀ τ, (V.sig τ).2 = q) (K : Subgroup (GL (Fin V.rank) (EAf D)))
    (hK : IsOpen ((K.comap (finE V) : Subgroup (GA D V)) : Set (GA D V)) ∧
      IsCompact ((levA V K : Subgroup (GA D V)) : Set (GA D V))) :
    ∃ μ 𝓕, if q = 0 then IsMeasDef V K μ 𝓕 else IsMeasFD V K μ 𝓕 := by
  split_ifs with h
  · choose ν hν hg using fun ρ : D.what₂.Tau =>
      GlobalTheory.Mem.DefiniteMeasure.exists_probHaar (V.sig (tauE D ρ)).1 _ (Or.inr ((hq (tauE D ρ)).trans h))
    obtain ⟨μ, hμ⟩ := GlobalTheory.LevelMeasure.exists_isMeasLevW D V hV K hK.1 hK.2
      (fun _ m => m.IsHaarMeasure ∧ IsProbabilityMeasure m) ν hν (fun ρ => (hg ρ _).2 rfl) fun ρ _ => (hg ρ _).1
    obtain ⟨𝓕, h𝓕⟩ := GlobalTheory.FundDomDiscrete.exists_fundDom D V μ hμ.1
    exact ⟨μ, 𝓕, hμ, h𝓕⟩
  · choose m hm using GlobalTheory.MinfMeasure.exists_isMinf
    obtain ⟨μ, hμ⟩ := GlobalTheory.LevelMeasure.exists_isMeasLevW D V hV K hK.1 hK.2 (fun _ m => IsMinf m) (fun _ => m _ _)
      (fun _ => (hm _ _).1) (fun _ => hm _ _) fun _ _ h => GlobalTheory.LevelMeasure.isMinf_unique (hm _ _) h
    obtain ⟨𝓕, h𝓕⟩ := GlobalTheory.FundDomDiscrete.exists_fundDom D V μ hμ.1
    exact ⟨μ, 𝓕, hμ, h𝓕⟩
end GlobalTheory.FunObj
