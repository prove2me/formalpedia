-- Prove2me | solution 1 for GlobalTheory.EvZeroStd.colInd_mem_SB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:33:13.455409+00:00
-- url     : https://prove2.me/submissions/21dc860e-f20f-44ab-8335-696d726c8ea7

import Mathlib
import Definitions.hex_c1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocPart
import Definitions.hex_cb.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocIsoRefl
import Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InsP
import Definitions.hex_fd.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantOfClose
import Definitions.hex_f3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitLocalSchwartzIntertwine
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_06.hex_61.Thm_GlobalTheory_StdPairCone_cball_stable
import Theorems.hex_eb.hex_a8.Thm_GlobalTheory_StdPairCone_hasCompactSupport_of_int
import Theorems.hex_ea.hex_8f.Thm_GlobalTheory_StdPairCone_isLocallyConstant_of_close
import Theorems.hex_3c.hex_c6.Thm_GlobalTheory_StdPairCone_unif_pow_facts
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes ValuativeRel
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.StdPairCone GlobalTheory.EvZeroStd
open GlobalTheory.Doubling (absE)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.EvZeroStd
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.EvZeroStd
theorem _root_.solution {m n : ℕ} {ϖ : kˣ} (hϖ : GlobalTheory.SplitFlip.IsUnif ϖ) (c : ℕ) (j₀ : Fin n) :
    colInd (ϖ ^ c) j₀ ∈ SB (Matrix (Fin m) (Fin n) k) := by
  have key : ∀ X Y : Matrix (Fin m) (Fin n) k,
      (∀ i j, valuation k (Y i j - X i j) ≤ valuation k ((ϖ ^ (c + 1) : kˣ) : k)) →
      ((∀ i j, X i j ∈ 𝒪[k]) ∧ ∀ i, X i j₀ ∈ GlobalTheory.SplitWeil.cball (ϖ ^ c)) →
      ((∀ i j, Y i j ∈ 𝒪[k]) ∧ ∀ i, Y i j₀ ∈ GlobalTheory.SplitWeil.cball (ϖ ^ c)) := fun X Y h hX => by
    refine ⟨fun i j => ?_, fun i => cball_stable hϖ (h i j₀) (hX.2 i)⟩
    have : Y i j = (Y i j - X i j) + X i j := by ring
    rw [this]
    exact add_mem (show valuation k (Y i j - X i j) ≤ 1 from (h i j).trans (unif_pow_facts hϖ c).1.le) (hX.1 i j)
  refine ⟨isLocallyConstant_of_close (ϖ ^ (c + 1)) _ fun X Y h => ?_, hasCompactSupport_of_int _ fun X hX => ?_⟩
  · classical
    unfold colInd
    refine if_congr ⟨key Y X fun i j => ?_, key X Y h⟩ rfl rfl
    rw [Valuation.map_sub_swap]
    exact h i j
  · unfold colInd at hX
    split_ifs at hX with h
    · exact h.1
    · exact absurd rfl hX
end GlobalTheory.EvZeroStd
