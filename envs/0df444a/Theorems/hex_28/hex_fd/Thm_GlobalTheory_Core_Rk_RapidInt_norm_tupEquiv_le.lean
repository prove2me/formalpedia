-- Prove2me | Theorems.hex_28.hex_fd.Thm_GlobalTheory_Core_Rk_RapidInt_norm_tupEquiv_le
-- name    : GlobalTheory.Core.Rk.RapidInt.norm_tupEquiv_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T18:10:55.593106+00:00
-- url     : https://prove2.me/theorems/28fdd386-81c8-5588-8eb7-c346dedf385a
-- title:
--   Rapid Int: norm tup Equiv le
-- statement:
--   The Rapid Int construction uses the norm tup Equiv le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IntegrableOfRapidDecay.lean#L81-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IntegrableOfRapidDecay.lean#L81-L98

import Mathlib
import Definitions.hex_c0.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsResRing
import Definitions.hex_bb.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegrableOfRapidDecay
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.RapidInt
open scoped TensorProduct ENNReal NNReal ComplexConjugate Matrix Topology
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Cont GlobalTheory.GaugeEx GlobalTheory.Core.Rk.NSing
open NumberField.mixedEmbedding
open scoped Classical
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {d : ℕ}
  (b : Module.Basis (Fin d) F E) (M n : ℕ)
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2000

theorem GlobalTheory.Core.Rk.RapidInt.norm_tupEquiv_le (X : Fin n → Fin M → Ainf F ⊗[F] E) : ‖tupEquiv F E b M n X‖ ≤ sizeTup b X := by sorry
