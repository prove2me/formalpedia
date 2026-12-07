-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Tail.B.deltaHalf_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:23:19.975616+00:00
-- url     : https://prove2.me/submissions/f48076f6-0a0b-40b2-b85f-d01f40ad04ee

import Definitions.hex_d3.hex_b1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LeviOf
import Definitions.hex_e4.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUpperTimesUnipotentMulBlockDiagonal
import Definitions.hex_92.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarIntegralNormalizedIntegralMatricesTwoSidedMu
import Definitions.hex_79.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsHalfBlockDetIntegralGLInvariant
import Definitions.hex_32.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportTwistedConstantTermSplitPlace
import Definitions.hex_d3.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermLocallyConstant
import Definitions.hex_e5.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLevelSubgroupProperties
import Definitions.hex_f1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SatakeParameterSphericalProductSpehQuotients
import Definitions.hex_72.hex_b4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_ParabolicFunctionLeftInvariant
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_24.hex_cc.Thm_GlobalTheory_CompanionTheory_IwLevels_KGL_eq_KO
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cb.hex_a5.Thm_GlobalTheory_SatInd_deltaHalf_eq_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcN.F2
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option synthInstance.maxHeartbeats 200000
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.F.Tail.B
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace PositivityTheory.Rg.BcB.F.Tail.B
theorem _root_.solution {a b : ℕ} (w : Pl E) (m : GLw a w × GLw b w) (h1 : m.1 ∈ GlobalTheory.LFun.KGL w a)
    (h2 : m.2 ∈ GlobalTheory.LFun.KGL w b) :
    (GlobalTheory.SmGL.deltaHalf (w.adicCompletion E) (GlobalTheory.SmGL.Two (Fin a) (Fin b))
      (GlobalTheory.SmGL.leviTwo (w.adicCompletion E) (Fin a) (Fin b) m) : ℂ) = 1 := by
  have hg : ∀ x : Bool, (GlobalTheory.SmGL.leviTwo (w.adicCompletion E) (Fin a) (Fin b) m) x ∈
      GlobalTheory.SplitWeil.KO (w.adicCompletion E) (GlobalTheory.SmGL.Two (Fin a) (Fin b) x) := by
    intro x
    cases x
    · show m.1 ∈ GlobalTheory.SplitWeil.KO (w.adicCompletion E) (Fin a)
      rw [← GlobalTheory.CompanionTheory.IwLevels.KGL_eq_KO]; exact h1
    · show m.2 ∈ GlobalTheory.SplitWeil.KO (w.adicCompletion E) (Fin b)
      rw [← GlobalTheory.CompanionTheory.IwLevels.KGL_eq_KO]; exact h2
  rw [GlobalTheory.SatInd.deltaHalf_eq_one hg, Units.val_one]
end PositivityTheory.Rg.BcB.F.Tail.B
