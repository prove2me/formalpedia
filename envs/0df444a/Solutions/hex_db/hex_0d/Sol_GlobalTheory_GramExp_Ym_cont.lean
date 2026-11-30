-- Prove2me | solution 1 for GlobalTheory.GramExp.Ym_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:37:59.843625+00:00
-- url     : https://prove2.me/submissions/9057d0c5-57f9-4093-99cb-bc198760cce9

import Mathlib
import Definitions.hex_7b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NCoords
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_96.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSmooth_ExpIntertwine
import Definitions.hex_e5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetImageBall
import Theorems.hex_86.hex_0b.Thm_GlobalTheory_GramExp_hOf_cont
import Theorems.hex_31.hex_1f.Thm_GlobalTheory_GramExp_blockM_cont

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SnMass
open scoped ENNReal
open GlobalTheory GlobalTheory.GramExp
namespace GlobalTheory.GramExp
theorem _root_.solution {a : ℕ} (d : Fin a → ℂ) (m : ℕ) : Continuous (Ym d m) := by
  have h1 : Continuous fun y : MP a m => (Matrix.of y.1 : Matrix (Fin m) (Fin a) ℂ) := continuous_fst
  exact continuous_const.matrix_mul (Continuous.fun_const_smul
    (blockM_cont (hOf_cont.comp continuous_snd) h1.matrix_conjTranspose h1 continuous_const) _)
end GlobalTheory.GramExp
