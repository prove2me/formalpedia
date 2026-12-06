-- Prove2me | Theorems.hex_30.hex_d5.Thm_GlobalTheory_WeilDirBound_norm_piInf_entry_le_heightGL
-- name    : GlobalTheory.WeilDirBound.norm_piInf_entry_le_heightGL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:52:45.856793+00:00
-- url     : https://prove2.me/theorems/30d5159f-4046-566a-b5ee-dc18c9ff9f69
-- title:
--   Weil Dir Bound: norm pi Inf entry le height GL
-- statement:
--   The Weil Dir Bound construction uses the norm pi Inf entry le height GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchBoundUnitaryAction.lean#L30-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchBoundUnitaryAction.lean#L30-L43

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_af.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DHRealAdSmul
import Definitions.hex_f0.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchAt
import Definitions.hex_5c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchBoundUnitaryAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThetaDecay
open scoped TensorProduct NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.WeilDirBound
open GlobalTheory.AdelicU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.WeilDirBound.norm_piInf_entry_le_heightGL {m : Type} [Fintype m] [DecidableEq m] (g : GL m (AF F ⊗[F] E))
    (w : InfinitePlace F) (τ : EmbOver E w) (i k : m) :
    ‖piInf τ ((g : Matrix m m (AF F ⊗[F] E)) i k)‖ ≤ (heightGL F g : ℝ) := by sorry
