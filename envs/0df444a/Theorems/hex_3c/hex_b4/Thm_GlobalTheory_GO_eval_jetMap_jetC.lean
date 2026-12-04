-- Prove2me | Theorems.hex_3c.hex_b4.Thm_GlobalTheory_GO_eval_jetMap_jetC
-- name    : GlobalTheory.GO.eval_jetMap_jetC
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:16:34.072153+00:00
-- url     : https://prove2.me/theorems/3cb4f146-2d6c-558d-a747-3f33f009a22a
-- title:
--   GO: eval jet Map jet C
-- statement:
--   The GO construction uses the eval jet Map jet C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/TrueWtAddSSNonneg.lean#L123-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/TrueWtAddSSNonneg.lean#L123-L135

import Mathlib
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalRingCardinality_DataForms
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TrueWtAddSSNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GO
open NumberField Formalism.L2.Col Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Forms
open MvPolynomial Formalism.L2.Ker
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {a b : ℕ}

theorem GlobalTheory.GO.eval_jetMap_jetC (D : D7) {a b : ℕ} (cD : D.what₂.Tau → ℂ) (G : Formalism.MainNotions.TaylorLogMetric.VC D a b → ℂ)
    (Q : MvPolynomial (Formalism.MainNotions.GL3Theta.FrV D a) ℂ) (y' : D.what₂.Tau → Matrix (Fin b) (Fin b) ℂ) :
    eval (fun v : D.what₂.Tau × Fin b × Fin b => y' v.1 v.2.1 v.2.2) (jetMap (jetC cD G) 0 Q) =
      Formalism.MainNotions.GL3Theta.applyAt0 D (Formalism.MainNotions.GL3Theta.polD D cD Q y') G := by sorry
