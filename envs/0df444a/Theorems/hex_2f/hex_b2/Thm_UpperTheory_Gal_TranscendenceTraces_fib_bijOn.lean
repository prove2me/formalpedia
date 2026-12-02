-- Prove2me | Theorems.hex_2f.hex_b2.Thm_UpperTheory_Gal_TranscendenceTraces_fib_bijOn
-- name    : UpperTheory.Gal.TranscendenceTraces.fib_bijOn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:24:58.780155+00:00
-- url     : https://prove2.me/theorems/2fb25cdb-9c86-5ac5-bb28-419cc667c3bb
-- title:
--   Transcendence Traces: fib bij On
-- statement:
--   The Transcendence Traces construction uses the fib bij On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TranscendenceTraces/IsolateSpec.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TranscendenceTraces/IsolateSpec.lean#L19-L27

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_c6.hex_1c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_WtDegConst
import Definitions.hex_0c.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_IsolateSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped TensorProduct
open UpperTheory UpperTheory.Gal UpperTheory.Gal.TranscendenceTraces

theorem UpperTheory.Gal.TranscendenceTraces.fib_bijOn {V U Z S : Scheme.{0}} {v : V ⟶ Z} {r : V ⟶ U} {p : Z ⟶ S} {u : U ⟶ S} (h : IsPullback v r p u)
    {Ω : Type} [Field Ω] (x : gp Ω ⟶ U) : Set.BijOn (fun z => z ≫ v) (fib r x) (fib p (x ≫ u)) := by sorry
