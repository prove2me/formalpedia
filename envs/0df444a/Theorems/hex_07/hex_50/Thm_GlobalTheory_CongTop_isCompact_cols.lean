-- Prove2me | Theorems.hex_07.hex_50.Thm_GlobalTheory_CongTop_isCompact_cols
-- name    : GlobalTheory.CongTop.isCompact_cols
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:32:53.287495+00:00
-- url     : https://prove2.me/theorems/075023fa-d8a3-537d-b103-e66650ffdf09
-- title:
--   Cong Top: is Compact cols
-- statement:
--   The Cong Top construction uses the is Compact cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FiniteAdelicUnitaryCongruenceTopology.lean#L95-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FiniteAdelicUnitaryCongruenceTopology.lean#L95-L105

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
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]
  {S : Type} [CommRing S] [Algebra S A]
variable [TopologicalSpace A] [IsTopologicalRing A]
omit [Fintype n]

theorem GlobalTheory.CongTop.isCompact_cols {C : Set (n → A)} (hC : IsCompact C) (u : Aˣ) :
    IsCompact {m : Matrix n n A | ∀ j, (fun i => (u : A) * m i j) ∈ C} := by sorry
