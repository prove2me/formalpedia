-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.intHint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:58:05.942309+00:00
-- url     : https://prove2.me/submissions/7c10a97b-39f4-47c9-8311-5efabeaffdc4

import Definitions.hex_13.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelRep
import Definitions.hex_75.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsumOutOfLe
import Definitions.hex_fa.hex_d3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_RStabApply
import Theorems.hex_84.hex_b2.Thm_PositivityTheory_Rg_BcB_F_Hint_relIndex_ne_zero
import Theorems.hex_6c.hex_da.Thm_PositivityTheory_Rg_BcB_F_Hint_mem_rStab
import Theorems.hex_6a.hex_21.Thm_PositivityTheory_Rg_BcB_F_Hint_ind_mul
import Theorems.hex_70.hex_be.Thm_PositivityTheory_Rg_BcB_F_Hint_idx_eq
import Theorems.hex_5d.hex_0b.Thm_PositivityTheory_Rg_BcB_F_Hint_int_cosets
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_b9.hex_9a.Thm_Formalism_LFunctionChainParameters_slopeLatticeData_relIndex_ne_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a0.hex_c7.Thm_GlobalTheory_CompanionTheory_HintLevel_hint_eq_level
import Theorems.hex_a0.hex_75.Thm_GlobalTheory_CuspDecay_measure_lt_top
import Theorems.hex_26.hex_99.Thm_GlobalTheory_UnitarySwap_SelfDual_inter


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open PositivityTheory.Rg.BcN.F2 (mconv)
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
attribute [local instance] borelG borelF borelH
namespace PositivityTheory.Rg.BcB.F
theorem _root_.solution : IntHint := by
  intro Γ _ _ _ _ _ ν _ K U f hKo hKc hUo hf hfU _
  have hVo : IsOpen ((U ⊓ K : Subgroup Γ) : Set Γ) := hUo.inter hKo
  have hVK : U ⊓ K ≤ K := inf_le_right
  have hidx : (U ⊓ K).relIndex K ≠ 0 := Hint.relIndex_ne_zero hVo hKc
  have hKf : ν K ≠ ⊤ := hKc.measure_lt_top.ne
  have hVf : ν (U ⊓ K : Subgroup Γ) ≠ ⊤ := ne_top_of_le_ne_top hKf (measure_mono hVK)
  have h1 := Hint.int_cosets ν (U ⊓ K) hVo hVf f hf fun v hv => hfU v (Subgroup.mem_inf.1 hv).1
  have h2 := Hint.int_cosets ν (U ⊓ K) hVo hVf ((K : Set Γ).indicator 1)
    (HasCompactSupport.intro hKc fun x hx => Set.indicator_of_notMem hx _)
    fun v hv => Hint.ind_mul K (Subgroup.mem_inf.1 hv).2
  have h3 : ∫ x, (K : Set Γ).indicator (1 : Γ → ℂ) x ∂ν = (ν.real K : ℂ) := by
    rw [show (1 : Γ → ℂ) = fun _ => (1 : ℂ) from rfl, integral_indicator_const _ hKo.measurableSet,
      Complex.real_smul, mul_one]
  rw [h3, Hint.idx_eq K (U ⊓ K) hVK hidx] at h2
  rw [GlobalTheory.CompanionTheory.HintLevel.hint_eq_level Γ K (U ⊓ K) f hVK
    (fun k hk => Hint.mem_rStab fun x => hfU k (Subgroup.mem_inf.1 hk).1 x) hidx, h1, h2]
  have hc : (((U ⊓ K).relIndex K : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hidx
  rw [mul_assoc, ← mul_assoc (((U ⊓ K).relIndex K : ℕ) : ℂ), mul_inv_cancel₀ hc, one_mul]
end PositivityTheory.Rg.BcB.F
