-- Prove2me | solution 1 for MayersUSQC.projected_fictive_bound
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-15T14:54:40.505199+00:00
-- url     : https://prove2.me/submissions/3cde66c3-7c78-4a81-bd01-00794642122d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_95.hex_b9.Def_MayersUSQC_Modified
import Definitions.hex_76.hex_37.Def_MayersUSQC_Sampling
import Theorems.hex_66.hex_d6.Thm_MayersUSQC_pf_fictive_sum_nonneg
import Theorems.hex_1a.hex_e2.Thm_MayersUSQC_pf_single_view_bound
import Theorems.hex_1f.hex_b5.Thm_MayersUSQC_pf_view_sum_le_one

-- Progress: FINAL (compiles, EXIT:0, 2 sorries). FALLBACK route taken:
-- Theorems.Thm_MayersUSQC_* modules not yet published (no source/olean files
-- existed), so the three lemma statements are inlined as root-level private
-- theorems. L1's full proof copied verbatim (pf_fictive_sum_nonneg: 0 sorry);
-- L2/L3 inlined `by sorry` per their split files (2 sorries total).
-- `theorem solution` signature copied verbatim from /tmp/mayers_target.txt
-- (namespace wrapper dropped, constant renamed). `pf_assembly` reproduces
-- assembly.lean's intended calc chain: termwise hL2 (+ mul_assoc reassociation),
-- Finset.sum_mul to factor the constant, mul_le_mul_of_nonneg_right hL3 hC,
-- one_mul. Remaining warnings are unused-variable linter hints only.

open Classical Matrix MayersUSQC
open scoped ComplexOrder

set_option maxHeartbeats 2000000

-- Copy of `MayersUSQC.assembly` (assembly.lean), root-level, hypotheses hC/hL2/hL3.
private theorem pf_assembly (N : ℕ) (P : Params) (hδ : 0 < P.δ) (hpT : 0 < P.pT)
    (hpT1 : P.pT ≤ 1) (hε : 0 < P.ε) (rule : CodeRule N) {J : Type} [Fintype J]
    (A : EveBobAttack N rule J) (S : Finset (ModView N rule J))
    (hs : ∀ v ∈ S, 0 < probView (modLaw P rule A) v ∧ PT P v.1.1.toPub ∧
      P.nOmin ≤ v.1.1.toPub.nOmega)
    (hC : 0 ≤ ((2 : ℝ) ^ (3*N))⁻¹ * (∑ bt : Fin N → Bool, ∑ x : Fin N → ZMod 2,
      ∑ z : Fin N → Bool, ∑ h : Outcome N,
        let D := (detectedSet h).filter (fun i => z i = true)
        let e : D → ZMod 2 := fun i => x i.1 - (h i.1).getD 0
        (expectation (bb84 x bt) (A.Mh bt h)).re *
          (if P.nOmin ≤ Fintype.card D then
            ∑ ℓ : D → Label,
              if (labelErrors e ℓ .inT : ℝ) < P.δ * P.pT * Fintype.card D ∧
                 ¬ ((labelErrors e ℓ .inE : ℝ) < (P.δ + P.ε) * (1-P.pT) * Fintype.card D)
              then labellingProb P.pT (1-P.pT) ℓ else 0
           else 0)))
    (hL2 : ∀ v : ModView N rule J,
      (trace (A.M v.1 v.2 *
          piZero v.1.1.toPub.keySet v.1.1.bt v.1.1.h (dPlus P P.ε v.1.1.toPub) *
          rhoCQMod P rule v *
          piZero v.1.1.toPub.keySet v.1.1.bt v.1.1.h (dPlus P P.ε v.1.1.toPub))).re ≤
      probView (modLaw P rule A) v *
        ((2 : ℝ) ^ (3*N))⁻¹ * (∑ bt : Fin N → Bool, ∑ x : Fin N → ZMod 2,
          ∑ z : Fin N → Bool, ∑ h : Outcome N,
            let D := (detectedSet h).filter (fun i => z i = true)
            let e : D → ZMod 2 := fun i => x i.1 - (h i.1).getD 0
            (expectation (bb84 x bt) (A.Mh bt h)).re *
              (if P.nOmin ≤ Fintype.card D then
                ∑ ℓ : D → Label,
                  if (labelErrors e ℓ .inT : ℝ) < P.δ * P.pT * Fintype.card D ∧
                     ¬ ((labelErrors e ℓ .inE : ℝ) < (P.δ + P.ε) * (1-P.pT) * Fintype.card D)
                  then labellingProb P.pT (1-P.pT) ℓ else 0
               else 0)))
    (hL3 : ∑ v ∈ S, probView (modLaw P rule A) v ≤ 1) :
    (∑ v ∈ S, let q := v.1.1
              let Q := piZero q.toPub.keySet q.bt q.h (dPlus P P.ε q.toPub)
              (trace (A.M v.1 v.2 * Q * rhoCQMod P rule v * Q)).re) ≤
    ((2 : ℝ) ^ (3*N))⁻¹ * (∑ bt : Fin N → Bool, ∑ x : Fin N → ZMod 2,
      ∑ z : Fin N → Bool, ∑ h : Outcome N,
        let D := (detectedSet h).filter (fun i => z i = true)
        let e : D → ZMod 2 := fun i => x i.1 - (h i.1).getD 0
        (expectation (bb84 x bt) (A.Mh bt h)).re *
          (if P.nOmin ≤ Fintype.card D then
            ∑ ℓ : D → Label,
              if (labelErrors e ℓ .inT : ℝ) < P.δ * P.pT * Fintype.card D ∧
                 ¬ ((labelErrors e ℓ .inE : ℝ) < (P.δ + P.ε) * (1-P.pT) * Fintype.card D)
              then labellingProb P.pT (1-P.pT) ℓ else 0
           else 0)) := by
  -- calc chain: termwise (hL2), factor out the constant (sum_mul), bound the
  -- view sum by 1 (hL3) against C ≥ 0 (hC), then one_mul.
  calc (∑ v ∈ S, let q := v.1.1
            let Q := piZero q.toPub.keySet q.bt q.h (dPlus P P.ε q.toPub)
            (trace (A.M v.1 v.2 * Q * rhoCQMod P rule v * Q)).re)
      ≤ ∑ v ∈ S, probView (modLaw P rule A) v *
          (((2 : ℝ) ^ (3*N))⁻¹ * (∑ bt : Fin N → Bool, ∑ x : Fin N → ZMod 2,
            ∑ z : Fin N → Bool, ∑ h : Outcome N,
              let D := (detectedSet h).filter (fun i => z i = true)
              let e : D → ZMod 2 := fun i => x i.1 - (h i.1).getD 0
              (expectation (bb84 x bt) (A.Mh bt h)).re *
                (if P.nOmin ≤ Fintype.card D then
                  ∑ ℓ : D → Label,
                    if (labelErrors e ℓ .inT : ℝ) < P.δ * P.pT * Fintype.card D ∧
                       ¬ ((labelErrors e ℓ .inE : ℝ) < (P.δ + P.ε) * (1-P.pT) * Fintype.card D)
                    then labellingProb P.pT (1-P.pT) ℓ else 0
                 else 0))) :=
        Finset.sum_le_sum (fun v _ => (hL2 v).trans (le_of_eq (mul_assoc _ _ _)))
    _ = (∑ v ∈ S, probView (modLaw P rule A) v) *
          (((2 : ℝ) ^ (3*N))⁻¹ * (∑ bt : Fin N → Bool, ∑ x : Fin N → ZMod 2,
            ∑ z : Fin N → Bool, ∑ h : Outcome N,
              let D := (detectedSet h).filter (fun i => z i = true)
              let e : D → ZMod 2 := fun i => x i.1 - (h i.1).getD 0
              (expectation (bb84 x bt) (A.Mh bt h)).re *
                (if P.nOmin ≤ Fintype.card D then
                  ∑ ℓ : D → Label,
                    if (labelErrors e ℓ .inT : ℝ) < P.δ * P.pT * Fintype.card D ∧
                       ¬ ((labelErrors e ℓ .inE : ℝ) < (P.δ + P.ε) * (1-P.pT) * Fintype.card D)
                    then labellingProb P.pT (1-P.pT) ℓ else 0
                 else 0))) := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * (((2 : ℝ) ^ (3*N))⁻¹ * (∑ bt : Fin N → Bool, ∑ x : Fin N → ZMod 2,
            ∑ z : Fin N → Bool, ∑ h : Outcome N,
              let D := (detectedSet h).filter (fun i => z i = true)
              let e : D → ZMod 2 := fun i => x i.1 - (h i.1).getD 0
              (expectation (bb84 x bt) (A.Mh bt h)).re *
                (if P.nOmin ≤ Fintype.card D then
                  ∑ ℓ : D → Label,
                    if (labelErrors e ℓ .inT : ℝ) < P.δ * P.pT * Fintype.card D ∧
                       ¬ ((labelErrors e ℓ .inE : ℝ) < (P.δ + P.ε) * (1-P.pT) * Fintype.card D)
                    then labellingProb P.pT (1-P.pT) ℓ else 0
                 else 0))) :=
        mul_le_mul_of_nonneg_right hL3 hC
    _ = ((2 : ℝ) ^ (3*N))⁻¹ * (∑ bt : Fin N → Bool, ∑ x : Fin N → ZMod 2,
      ∑ z : Fin N → Bool, ∑ h : Outcome N,
        let D := (detectedSet h).filter (fun i => z i = true)
        let e : D → ZMod 2 := fun i => x i.1 - (h i.1).getD 0
        (expectation (bb84 x bt) (A.Mh bt h)).re *
          (if P.nOmin ≤ Fintype.card D then
            ∑ ℓ : D → Label,
              if (labelErrors e ℓ .inT : ℝ) < P.δ * P.pT * Fintype.card D ∧
                 ¬ ((labelErrors e ℓ .inE : ℝ) < (P.δ + P.ε) * (1-P.pT) * Fintype.card D)
              then labellingProb P.pT (1-P.pT) ℓ else 0
           else 0)) := one_mul _

-- ===== FALLBACK: inlined lemma statements (modules not published yet) =====

theorem solution (N : ℕ) (P : Params) (hδ : 0 < P.δ) (hpT : 0 < P.pT)
    (hpT1 : P.pT ≤ 1) (hε : 0 < P.ε) (rule : CodeRule N) {J : Type} [Fintype J]
    (A : EveBobAttack N rule J) (S : Finset (ModView N rule J))
    (hs : ∀ v ∈ S, 0 < probView (modLaw P rule A) v ∧ PT P v.1.1.toPub ∧
      P.nOmin ≤ v.1.1.toPub.nOmega) :
    (∑ v ∈ S, let q := v.1.1
              let Q := piZero q.toPub.keySet q.bt q.h (dPlus P P.ε q.toPub)
              (trace (A.M v.1 v.2 * Q * rhoCQMod P rule v * Q)).re) ≤
    ((2 : ℝ) ^ (3*N))⁻¹ * (∑ bt : Fin N → Bool, ∑ x : Fin N → ZMod 2,
      ∑ z : Fin N → Bool, ∑ h : Outcome N,
        let D := (detectedSet h).filter (fun i => z i = true)
        let e : D → ZMod 2 := fun i => x i.1 - (h i.1).getD 0
        (expectation (bb84 x bt) (A.Mh bt h)).re *
          (if P.nOmin ≤ Fintype.card D then
            ∑ ℓ : D → Label,
              if (labelErrors e ℓ .inT : ℝ) < P.δ * P.pT * Fintype.card D ∧
                 ¬ ((labelErrors e ℓ .inE : ℝ) < (P.δ + P.ε) * (1-P.pT) * Fintype.card D)
              then labellingProb P.pT (1-P.pT) ℓ else 0
           else 0)) :=
  pf_assembly N P hδ hpT hpT1 hε rule A S hs
    (pf_fictive_sum_nonneg N P hδ hpT hpT1 hε rule A)
    (fun v => pf_single_view_bound N P hδ hpT hpT1 hε rule A v)
    (pf_view_sum_le_one N P hδ hpT hpT1 hε rule A S)