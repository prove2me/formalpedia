-- Prove2me | solution 1 for GlobalTheory.Mem.RowCoord.isIntegral_of_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:01:59.703537+00:00
-- url     : https://prove2.me/submissions/9fa0fb37-fd57-4379-993a-21deaf5ceaa2

import Mathlib
import Definitions.hex_cd.hex_77.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_JoinEquivEqAtReference
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_2c.hex_16.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EventuallyCongOne
import Definitions.hex_28.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LamRdefEqSgTrue
import Definitions.hex_c9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsDeco
import Definitions.hex_0f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresBasic
import Definitions.hex_21.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVecMemHatSwap
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_0f.hex_89.Def_Formalism_LocalToGlobal_Columns_RowFormsGood
import Definitions.hex_34.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIntegralOfLine
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_7f.hex_67.Thm_Formalism_IndefR_Bridge_ClassPres_span_eq
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_8a.hex_00.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_fg
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_c0.hex_87.Thm_GlobalTheory_EmbSpan_span_eq_top
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_ac.hex_e9.Thm_GlobalTheory_PrincipalCompletion_fg
import Theorems.hex_1f.hex_e4.Thm_GlobalTheory_RepUniq_span_eq_top
import Theorems.hex_8f.hex_52.Thm_GlobalTheory_ThetaCoord_span_eq_top
import Theorems.hex_b0.hex_7d.Thm_GlobalTheory_ZV_FormSec_span_eq_top
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.RowCoord
open NumberField Module Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.Col
variable {K : Type} [Field K] [NumberField K] [StarRing K]
omit [StarRing K]
namespace GlobalTheory.Mem.RowCoord
theorem _root_.solution {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    (N : Submodule (𝓞 K) V) (hN : Submodule.IsLattice K N) {v : V} (hv : v ≠ 0) (l : K)
    (h : ∀ a : K, a • v ∈ N → l • a • v ∈ N) : IsIntegral (𝓞 K) l := by
  let M : Submodule (𝓞 K) V := N ⊓ (Submodule.span K {v}).restrictScalars (𝓞 K)
  have hM : M.FG := by
    haveI : Module.Finite (𝓞 K) N := Module.Finite.iff_fg.2 hN.fg
    exact Submodule.FG.of_le_of_isNoetherian (inf_le_left : M ≤ N)
  have hne : M ≠ ⊥ := by
    have hv' : v ∈ Submodule.span K (N : Set V) := hN.span_eq_top ▸ Submodule.mem_top
    obtain ⟨a, ha⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors (𝓞 K)) K (N : Set V) v hv'
    rw [Submodule.span_eq] at ha
    refine (Submodule.ne_bot_iff _).2 ⟨(a : 𝓞 K) • v, ⟨ha, ?_⟩, ?_⟩
    · exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
    · rw [← algebraMap_smul K]
      exact smul_ne_zero (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors a.2) hv
  refine isIntegral_of_smul_mem_submodule M hne hM l ?_
  rintro n ⟨h1, h2⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h2
  exact ⟨h a h1, Submodule.smul_mem (Submodule.span K {v}) l h2⟩
end GlobalTheory.Mem.RowCoord
