-- Prove2me | Theorems.hex_16.hex_7d.Thm_GlobalTheory_CongTop_isOpen_isCompact_of_bounds
-- name    : GlobalTheory.CongTop.isOpen_isCompact_of_bounds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:33:32.452173+00:00
-- url     : https://prove2.me/theorems/167d3469-224e-5ca0-959c-017bb7b1da23
-- title:
--   Cong Top: is Open is Compact of bounds
-- statement:
--   The Cong Top construction uses the is Open is Compact of bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FiniteAdelicUnitaryCongruenceTopology.lean#L170-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FiniteAdelicUnitaryCongruenceTopology.lean#L170-L184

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

theorem GlobalTheory.CongTop.isOpen_isCompact_of_bounds (R : Subring A) (ho : IsOpen (R : Set A)) (hc : IsCompact (R : Set A))
    (Λ : Submodule S (n → A)) (u v : Aˣ)
    (hu : ∀ w : n → A, (∀ i, w i ∈ R) → (fun i => (u : A) * w i) ∈ Λ)
    (hv : ∀ w ∈ Λ, ∀ i, (v : A) * w i ∈ R) :
    IsOpen (Λ : Set (n → A)) ∧ IsCompact (Λ : Set (n → A)) := by sorry
