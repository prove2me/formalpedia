-- Prove2me | solution 1 for Formalism.L2.DIV.frobUnitMod_of_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:53:03.251141+00:00
-- url     : https://prove2.me/submissions/b2e04590-acd1-40e0-be4c-bb69121e48dc

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_eb.hex_8a.Def_Formalism_LogFactorialIndices_StatementSize
import Definitions.hex_08.hex_e5.Def_Formalism_QuotientMetricDivisors_TheoremDivIneqRowsShift
import Definitions.hex_c8.hex_cb.Def_Formalism_MirabolicMackeyTheory_StatementT
import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
open scoped BigOperators
namespace Formalism.L2.DIV
theorem _root_.solution {M p : ℕ} (h : Nat.Coprime p M) : frobUnitMod M p = ZMod.unitOfCoprime p h := by
  have h0 : M.factorization p = 0 := by
    by_cases hp : p.Prime
    · exact Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.1 h)
    · exact Nat.factorization_eq_zero_of_not_prime M hp
  have k1 : ∀ (A : ℕ), A = M → ∀ w : ZMod M, ((w.cast : ZMod A) = (p : ZMod A) ↔ w = (p : ZMod M)) := by
    rintro A rfl w
    rw [ZMod.cast_id]
  have k2 : ∀ (B : ℕ), B = 1 → ∀ w : ZMod M, (w.cast : ZMod B) = 1 := by
    rintro B rfl w
    exact Subsingleton.elim _ _
  have key : ∀ w : (ZMod M)ˣ, (((w : ZMod M).cast : ZMod (ordCompl[p] M)) = (p : ZMod (ordCompl[p] M)) ∧
      ((w : ZMod M).cast : ZMod (ordProj[p] M)) = 1) ↔ w = ZMod.unitOfCoprime p h := by
    intro w
    rw [k1 _ (by rw [h0, pow_zero, Nat.div_one]), and_iff_left (k2 _ (by rw [h0, pow_zero]) _), Units.ext_iff,
      ZMod.coe_unitOfCoprime]
  have hex : ∃ w : (ZMod M)ˣ, ((w : ZMod M).cast : ZMod (ordCompl[p] M)) = (p : ZMod (ordCompl[p] M)) ∧
      ((w : ZMod M).cast : ZMod (ordProj[p] M)) = 1 := ⟨_, (key _).2 rfl⟩
  unfold frobUnitMod
  rw [dif_pos hex]
  exact (key _).1 hex.choose_spec
end Formalism.L2.DIV
