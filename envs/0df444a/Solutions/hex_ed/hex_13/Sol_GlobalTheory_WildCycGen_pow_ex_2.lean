-- Prove2me | solution 2 for GlobalTheory.WildCycGen.pow_ex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:46:42.807412+00:00
-- url     : https://prove2.me/submissions/7224ea7a-7ce0-481f-8f5e-ee0003a3c638

import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_2f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CentralIdemCoeff
import Definitions.hex_58.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CycZBridge
import Definitions.hex_d4.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAlgebraMapPadicInt
import Definitions.hex_31.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixOfStabilizerTrivial
import Definitions.hex_83.hex_96.Def_Development_AutomorphicArithmetic_CyclotomicBounds_FactorizationConductorLeLocalLevel
import Definitions.hex_16.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWildInertiaGeneratingCyclotomicValue
import Theorems.hex_4c.hex_f7.Thm_GlobalTheory_WildCycGen_ex_modEq
import Theorems.hex_2b.hex_33.Thm_GlobalTheory_WildCycGen_ex_dvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module TensorProduct GlobalTheory.Pass
noncomputable section
open GlobalTheory GlobalTheory.WildCycGen
namespace GlobalTheory.WildCycGen
theorem _root_.solution {Q : Type*} [Group Q] {l : ℕ} (hl : l.Prime) (x : Q) {d : ℕ} (hd : 0 < d)
    (hx : x ^ d = 1) :
    (∀ k, d ≤ k → x ^ ex hl k = x ^ ex hl d) ∧ x ^ (ex hl d * l ^ d.factorization l) = 1 := by
  set a := d.factorization l
  set d' := d / l ^ a
  have hdd : l ^ a * d' = d := Nat.ordProj_mul_ordCompl_eq_self d l
  have hco : (l ^ a).Coprime d' := Nat.Coprime.pow_left a (Nat.coprime_ordCompl hl hd.ne')
  have hla : l ^ a ≤ d := Nat.le_of_dvd hd (Nat.ordProj_dvd d l)
  have ha : a < l ^ a := Nat.lt_pow_self hl.one_lt
  have hdvd : ∀ k, d ≤ k → d' ∣ ex hl k := fun k hk =>
    (Nat.ordCompl_dvd_ordCompl_of_dvd (Nat.dvd_factorial hd hk) l).trans (ex_dvd hl k)
  have hmod1 : ∀ k, d ≤ k → ex hl k ≡ 1 [MOD l ^ a] := fun k hk =>
    Nat.ModEq.of_dvd (Nat.pow_dvd_pow l (by omega)) (ex_modEq hl k)
  have hord : orderOf x ∣ d := orderOf_dvd_of_pow_eq_one hx
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [pow_eq_pow_iff_modEq]
    refine Nat.ModEq.of_dvd hord ?_
    have h := (Nat.modEq_and_modEq_iff_modEq_mul hco).1 ⟨(hmod1 k hk).trans (hmod1 d le_rfl).symm,
      (Nat.modEq_zero_iff_dvd.2 (hdvd k hk)).trans (Nat.modEq_zero_iff_dvd.2 (hdvd d le_rfl)).symm⟩
    rwa [hdd] at h
  · obtain ⟨t, ht⟩ := hdvd d le_rfl
    have e : ex hl d * l ^ a = d * t := by rw [ht, ← hdd]; ring
    rw [e, pow_mul, hx, one_pow]
end GlobalTheory.WildCycGen
