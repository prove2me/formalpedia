-- Prove2me | Theorems.hex_28.hex_db.Thm_GlobalTheory_CompanionTheory_Conc_enorm_sub_sm_sq_le
-- name    : GlobalTheory.CompanionTheory.Conc.enorm_sub_sm_sq_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:52:28.768491+00:00
-- url     : https://prove2.me/theorems/28dbbd91-71ea-5bce-99f8-1e9501efd4e8
-- title:
--   Conc: enorm sub sm sq le
-- statement:
--   The Conc construction uses the enorm sub sm sq le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothingFundamentalDomainBound.lean#L27-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothingFundamentalDomainBound.lean#L27-L65

import Mathlib
import Definitions.hex_27.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_AllLeaves
import Definitions.hex_d5.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UfamConst
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_f9.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothingFundamentalDomainBound
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ENNReal
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Polynomial
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs GlobalTheory.CompanionTheory.Conc
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Conc

theorem GlobalTheory.CompanionTheory.Conc.enorm_sub_sm_sq_le (E : Type) [Field E] [NumberField E] (N : ℕ)
    [MeasurableSpace (archGroup E N)] [BorelSpace (archGroup E N)]
    (ν : Measure (archGroup E N)) [ν.IsHaarMeasure] (β : archGroup E N → ℝ) (hk : Ker ν β)
    (f : AdelicGLn.AdelicGL E N → ℂ) (hf : Continuous f) (x : AdelicGLn.AdelicGL E N) :
    ‖f x - sm ν β f x‖ₑ ^ 2 ≤ ∫⁻ y, ‖f (x * infEmb E N y) - f x‖ₑ ^ 2
      ∂(ν.withDensity fun y => ENNReal.ofReal (β y)) := by sorry
