-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.F5.levelFactor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:35:27.675522+00:00
-- url     : https://prove2.me/submissions/48c9bde4-b597-477f-baaa-46fdb73eaa04

import Mathlib
import Definitions.hex_57.hex_15.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_FinCut
import Definitions.hex_98.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSphericalFactorOfSphericalSubquotient
import Definitions.hex_7c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedIff
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_00.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_PLevelFactorB
import Theorems.hex_a9.hex_16.Thm_PositivityTheory_Rg_BcB_F_F5_LevelFixedParabolic_fixed_ne_bot_mono
import Theorems.hex_5f.hex_eb.Thm_PositivityTheory_Rg_BcB_F_F5_LevelFixedParabolic_coreH_le
import Theorems.hex_72.hex_94.Thm_PositivityTheory_Rg_BcB_F_F5_LevelFixedParabolic_conj_mem_coreH
import Theorems.hex_3d.hex_d5.Thm_PositivityTheory_Rg_BcB_F_F5_LevelFixedParabolic_KO_le_coreH
import Theorems.hex_48.hex_ee.Thm_PositivityTheory_Rg_BcB_F_F5_LevelFixedParabolic_isOpen_coreH
import Theorems.hex_d5.hex_40.Thm_PositivityTheory_Rg_BcB_F_F5_LevelFixedParabolic_isOpen_Ki
import Theorems.hex_bd.hex_d2.Thm_PositivityTheory_Rg_BcB_F_F5_LevelFixedParabolic_KO_le_Ki
import Theorems.hex_b1.hex_24.Thm_PositivityTheory_Rg_BcB_F_F5_LevelFixedParabolic_exists_fixed_factor
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dd.hex_b5.Thm_GlobalTheory_SmGL_SphCompletion_KO_completion
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SmGL.DepthZero GlobalTheory.LocLanglands.SphFac
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.F5
open LevelFixedParabolic
namespace PositivityTheory.Rg.BcB.F.F5
theorem _root_.solution : LevelFactor := by
  intro E _ _ _ w c n N h K hK
  have hKO : ∀ m, GlobalTheory.LFun.KGL w m = KO (w.adicCompletion E) (Fin m) := fun m =>
    (GlobalTheory.SmGL.SphCompletion.KO_completion w m).symm
  refine ⟨Ki (m := fun i => Fin (N i)) (w.adicCompletion E) (stdBlocks N h) (coreH (w.adicCompletion E) (Fin n) K),
    fun i => isOpen_Ki (stdBlocks N h) (isOpen_coreH hK) i, fun hle i => ?_, fun σ hσ i => ?_⟩
  · rw [hKO n] at hle
    rw [hKO (N i)]
    exact KO_le_Ki (stdBlocks N h) (KO_le_coreH hle) i
  · exact exists_fixed_factor (stdBlocks N h) (fun i => (σ i).ρ) _ (fun c hc x hx => conj_mem_coreH K hc hx)
      (fixed_ne_bot_mono (coreH_le K) hσ) i
end PositivityTheory.Rg.BcB.F.F5
