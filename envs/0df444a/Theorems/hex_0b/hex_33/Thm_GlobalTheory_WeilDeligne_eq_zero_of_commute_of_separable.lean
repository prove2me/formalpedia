-- Prove2me | Theorems.hex_0b.hex_33.Thm_GlobalTheory_WeilDeligne_eq_zero_of_commute_of_separable
-- name    : GlobalTheory.WeilDeligne.eq_zero_of_commute_of_separable
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:43:40.774246+00:00
-- url     : https://prove2.me/theorems/0b3396b7-3276-5a88-b291-2af936469e73
-- title:
--   Weil Deligne: eq zero of commute of separable
-- statement:
--   The Weil Deligne construction uses the eq zero of commute of separable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NoMonodromyOfInertiaSeparableCharpoly.lean#L8-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NoMonodromyOfInertiaSeparableCharpoly.lean#L8-L42

import Mathlib
import Definitions.hex_30.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAttachedHodge
import Definitions.hex_51.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NoMonodromyOfInertiaSeparableCharpoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial Formalism.L2.Host GlobalTheory.Pst GlobalTheory.GalOfCusp GlobalTheory.TripleLocal GlobalTheory.TypeLeaf
open GlobalTheory GlobalTheory.WeilDeligne

theorem GlobalTheory.WeilDeligne.eq_zero_of_commute_of_separable {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {f N : Module.End ℂ V} (hf : f.charpoly.Separable)
    (hc : Commute f N) (hN : IsNilpotent N) : N = 0 := by sorry
