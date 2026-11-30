-- Prove2me | Theorems.hex_38.hex_8f.Thm_GlobalTheory_CongTop_exists_topology
-- name    : GlobalTheory.CongTop.exists_topology
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:33:33.563375+00:00
-- url     : https://prove2.me/theorems/388f2cf1-0504-55fc-8823-c940897e4c78
-- title:
--   Cong Top: exists topology
-- statement:
--   The Cong Top construction uses the exists topology property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FiniteAdelicUnitaryCongruenceTopology.lean#L257-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FiniteAdelicUnitaryCongruenceTopology.lean#L257-L324

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d5.hex_a1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AdelstabL
import Definitions.hex_eb.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralFiniteAdeleCompleteSeparated
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
open Matrix Topology Filter IsDedekindDomain
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CongTop
open Formalism.UG Formalism.UG.P
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.CongTop.exists_topology (σ : E →ₐ[F] E) : ∃ t : TopologicalSpace (E ⊗[F] Af F),
    IsTopologicalRing (E ⊗[F] Af F) ∧ T2Space (E ⊗[F] Af F) ∧ SecondCountableTopology (E ⊗[F] Af F) ∧
    IsOpen (IntAf F E : Set (E ⊗[F] Af F)) ∧ IsCompact (IntAf F E : Set (E ⊗[F] Af F)) ∧
    Continuous (sigR σ (Af F)) ∧
    ∀ W ∈ 𝓝 (0 : E ⊗[F] Af F), ∃ g : ℕ, 1 ≤ g ∧ (g : E ⊗[F] Af F) ∈ W := by sorry
