-- Prove2me | Theorems.hex_41.hex_a1.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstMod_lt_top_iff_c15228afcdd2
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstMod_lt_top_iff_c15228afcdd2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:05:48.83341+00:00
-- url     : https://prove2.me/theorems/41a1a27e-de1b-5abb-b3c3-d12a05d0baa2
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Const Mod lt top iff c15228afcdd2: P2 M Global Theory Companion Theory Hypotheses  Const Mod lt top iff c15228afcdd2
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Const Mod lt top iff c15228afcdd2 construction uses the P2 M Global Theory Companion Theory Hypotheses  Const Mod lt top iff c15228afcdd2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConstantTermModerateGrowthInherited.lean#L167-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConstantTermModerateGrowthInherited.lean#L167-L169

import Mathlib
import Definitions.hex_be.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MemFormsOnOfMemSpan
import Definitions.hex_09.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicConstantTermParabolic
import Definitions.hex_0f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviDecompositionGradedIsotropicFlagStatement
import Definitions.hex_63.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousIteratedRealLineDerivUnitaryAdelicStatement
import Definitions.hex_32.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealOneParamProductChartAdelicUnitaryStatement
import Definitions.hex_28.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousIteratedFDerivRealOneParamProductLevelStatement
import Definitions.hex_89.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffConstantTermCocompactSmoothParameterFamiStatement
import Definitions.hex_89.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConstantTermModerateGrowthInherited
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.ConstMod
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut
open GlobalTheory.AutomorphicL2Unitary (LeftInv)
open GlobalTheory.Cusp (Cocompact constTermOn)
open GlobalTheory.UAut.ConstAut
open GlobalTheory.ThK.SmoothLev (IsSmModOn)
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstMod_lt_top_iff_c15228afcdd2 {r : ℕ} (S : Finset (Fin r)) (i : Fin r) : i.val < top S ↔ ∃ k ∈ S, i ≤ k := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«ConstMod».«lt_top_iff» := P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstMod_lt_top_iff_c15228afcdd2
