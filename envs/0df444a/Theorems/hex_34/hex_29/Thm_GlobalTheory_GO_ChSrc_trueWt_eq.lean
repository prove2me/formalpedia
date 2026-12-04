-- Prove2me | Theorems.hex_34.hex_29.Thm_GlobalTheory_GO_ChSrc_trueWt_eq
-- name    : GlobalTheory.GO.ChSrc.trueWt_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:55:31.461883+00:00
-- url     : https://prove2.me/theorems/3429bdbd-9f19-51b1-ba06-3dd2e0f79c9e
-- title:
--   Ch Src: true Wt eq
-- statement:
--   The Ch Src construction uses the true Wt eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/TrueWtAddSSNonneg.lean#L334-L334
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/TrueWtAddSSNonneg.lean#L334-L334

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
open GlobalTheory.GO.ChSrc
variable {X : Fields} {R : Ranks} (A : ChSrc X R) (σ : X.K →+* ℂ)

theorem GlobalTheory.GO.ChSrc.trueWt_eq {Word : Type} (W : Wts X Word R) (u : Word) (i : ℕ) : trueWt (W.hc u) i = W.lamTrue u i := by sorry
