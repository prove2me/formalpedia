-- Prove2me | Theorems.hex_3f.hex_1e.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstMod_top_mono_77e3b980fb37
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstMod_top_mono_77e3b980fb37
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:05:38.115414+00:00
-- url     : https://prove2.me/theorems/3f1e9723-ffad-5777-ba2b-27e13a23673b
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Const Mod top mono 77e3b980fb37: P2 M Global Theory Companion Theory Hypotheses  Const Mod top mono 77e3b980fb37
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Const Mod top mono 77e3b980fb37 construction uses the P2 M Global Theory Companion Theory Hypotheses  Const Mod top mono 77e3b980fb37 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConstantTermModerateGrowthInherited.lean#L165-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConstantTermModerateGrowthInherited.lean#L165-L165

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstMod_top_mono_77e3b980fb37 {r : ℕ} {S T : Finset (Fin r)} (h : S ⊆ T) : top S ≤ top T := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«ConstMod».«top_mono» := P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstMod_top_mono_77e3b980fb37
