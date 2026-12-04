-- Prove2me | Theorems.hex_1a.hex_0b.Thm_GlobalTheory_ThK_Dbl_Off_mem_span
-- name    : GlobalTheory.ThK.Dbl.Off.mem_span
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:18:27.891467+00:00
-- url     : https://prove2.me/theorems/1a0bf6fb-7d2e-565b-9f3f-a90ae5e73b7d
-- title:
--   Off: mem span
-- statement:
--   The Off construction uses the mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/OffOpen.lean#L59-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/OffOpen.lean#L59-L69

import Definitions.hex_7a.hex_b4.Def_Development_WeilBound_ThetaLifts_LatticeBasics_OffOpenAlt
import Definitions.hex_41.hex_70.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldB
import Definitions.hex_7e.hex_42.Def_Development_WeilBound_ThetaLifts_LatticeBasics_OffOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Matrix PositivityTheory.ThKEnd
open GlobalTheory.ThK.Dbl.Off
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}

theorem GlobalTheory.ThK.Dbl.Off.mem_span {C : Matrix (Fin n) (Fin n) E} {w : Fin n → AE F E} :
    w ∈ Submodule.span (AE F E) (incV F '' (LinearMap.range C.mulVecLin : Set (Fin n → E))) ↔ ∃ x, incM F C *ᵥ x = w := by sorry
