-- Prove2me | Theorems.hex_17.hex_86.Thm_GlobalTheory_LKDef_HeckeTraceExample_hyps_ex
-- name    : GlobalTheory.LKDef.HeckeTraceExample.hyps_ex
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:42:10.727982+00:00
-- url     : https://prove2.me/theorems/1786e316-2c9f-5663-ac68-36b36f48594d
-- title:
--   Hecke Trace Example: hyps ex
-- statement:
--   The Hecke Trace Example construction uses the hyps ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PlaceShiftStatements/TraceDefinitePairsEqAutomorphicTrace.lean#L130-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PlaceShiftStatements/TraceDefinitePairsEqAutomorphicTrace.lean#L130-L157

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagHermitianTrivialOfSumFourSquares
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_bc.hex_cb.Thm_GlobalTheory_LKCx_hyps_ex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKDef
variable {p : ℕ} [Fact p.Prime]
open GlobalTheory.LKDef.HeckeTraceExample
open GlobalTheory.LKTrip.Example GlobalTheory.LKMid.Example GlobalTheory.LKDef.Example

theorem GlobalTheory.LKDef.HeckeTraceExample.hyps_ex :
    (ex 1 one_ne_zero).a = 1 ∧
    (∀ (B : DForm (ex 1 one_ne_zero)) (y : GlobalTheory.LKCx.grp (ex 1 one_ne_zero) B.β),
      (minpoly (ex 1 one_ne_zero).F ((y.1.1 : (ex 1 one_ne_zero).Cˣ) : (ex 1 one_ne_zero).C)).natDegree =
        (ex 1 one_ne_zero).n →
      (minpoly (ex 1 one_ne_zero).F ((y.1.1 : (ex 1 one_ne_zero).Cˣ) : (ex 1 one_ne_zero).C)).Separable →
      LinearMap.trace ℂ ℂ (Representation.trivial ℂ ((ex 1 one_ne_zero).Cˣ × ℚˣ) ℂ y.1) =
        (fun _ => (1 : ℂ)) (minpoly (ex 1 one_ne_zero).F ((y.1.1 : (ex 1 one_ne_zero).Cˣ) : (ex 1 one_ne_zero).C))) ∧
    ∃ (L : (ex 1 one_ne_zero).Level) (f : (ex 1 one_ne_zero).GAf → ℂ) (K' : Subgroup (Gr (ex 1 one_ne_zero) 1))
      (f' : Gr (ex 1 one_ne_zero) 1 → ℂ), f 1 = 1 ∧ f' 1 = 1 ∧
      IsTest (MonoidHom.id _) L.K.toSubgroup L.K.toSubgroup f ∧
      (∀ k ∈ L.K.toSubgroup, ∀ k' ∈ L.K.toSubgroup, ∀ g, f (k * g * k') = f g) ∧
      IsTest (sigG (ex 1 one_ne_zero) 1) (KHT 5 (ex 1 one_ne_zero).m (ex 1 one_ne_zero).n 1 (ex 1 one_ne_zero).Fw) K' f' ∧
      (∀ k ∈ K', ∀ k' ∈ K', ∀ g, f' (k * g * k') = f' g) ∧
      (∀ (B : DForm (ex 1 one_ne_zero)) (x : (AfP 5 ⊗[ℚ] (ex 1 one_ne_zero).C)ˣ) (t : (AfP 5)ˣ)
          (hx : Triv (ex 1 one_ne_zero) (AfP 5) B.β x t) (y : GlobalTheory.LKCx.grp (ex 1 one_ne_zero) B.β),
          ¬ RegIrr (ex 1 one_ne_zero) ((y.1.1 : (ex 1 one_ne_zero).Cˣ) : (ex 1 one_ne_zero).C) →
        GlobalTheory.LKCount.orbK (MonoidHom.id _) (L.K.toSubgroup.prod K') (B.embAt x t hx y)
          (fun h => f h.1 * f' h.2) = 0) ∧
      Nonempty (DFCls (ex 1 one_ne_zero)) := by sorry
