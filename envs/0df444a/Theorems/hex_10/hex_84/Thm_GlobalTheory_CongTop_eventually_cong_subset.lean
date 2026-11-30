-- Prove2me | Theorems.hex_10.hex_84.Thm_GlobalTheory_CongTop_eventually_cong_subset
-- name    : GlobalTheory.CongTop.eventually_cong_subset
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:32:48.124862+00:00
-- url     : https://prove2.me/theorems/10849c5b-fd1d-5966-a045-9ffe8913dca3
-- title:
--   Cong Top: eventually cong subset
-- statement:
--   The Cong Top construction uses the eventually cong subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FiniteAdelicUnitaryCongruenceTopology.lean#L122-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FiniteAdelicUnitaryCongruenceTopology.lean#L122-L151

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

theorem GlobalTheory.CongTop.eventually_cong_subset {Λ : Submodule S (n → A)}
    (hc : IsCompact (Λ : Set (n → A))) (u : Aˣ) (hu : ∀ j, (Pi.single j (u : A) : n → A) ∈ Λ)
    {W : Set (GL n A)} (hW : W ∈ 𝓝 1) : ∀ᶠ a : A in 𝓝 0, (cong Λ a : Set (GL n A)) ⊆ W := by sorry
