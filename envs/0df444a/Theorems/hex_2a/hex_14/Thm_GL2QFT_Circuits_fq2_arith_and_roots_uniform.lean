-- Prove2me | Theorems.hex_2a.hex_14.Thm_GL2QFT_Circuits_fq2_arith_and_roots_uniform
-- name    : GL2QFT.Circuits.fq2_arith_and_roots_uniform
-- status  : Open
-- author  : @dmitry
-- created : 2026-11-29T19:14:00.48834+00:00
-- url     : https://prove2.me/theorems/2a14f91e-6f0f-56a8-8df8-33e25dc2289f
-- title:
--   Uniform reversible finite-field F_q2 arithmetic, comparisons, and quadratic root extraction
-- statement:
--   Uniform polynomial-size reversible circuits for finite-field arithmetic over $\mathbb{F}_{q^2}$, cyclic-order modular arithmetic over $\mathbb{Z}/(q-1)\mathbb{Z}$ and $\mathbb{Z}/(q^2-1)\mathbb{Z}$, basis and equality predicates, and quadratic square-root / Artin-Schreier root extraction in both odd characteristic and characteristic $2$.
-- source:
--   Bruinsma, Posta, Stokvis, Grinko, Ozols (2026), Quantum Fourier transform toolbox, arXiv:2608.28573, Section 6.2

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves

open Classical
open GL2QFT GL2QFT.Supplement GL2QFT.Supplement.TotalA GL2QFT.Supplement.AGammaGates QAlgorithms QAlgorithms.Complexity

namespace GL2QFT
namespace Circuits

theorem fq2_arith_and_roots_uniform :
    UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D => appendCode (zmodCode D.labW (D.q - 1)) (zmodCode D.labW (D.q - 1)))
      (fun D => appendCode (zmodCode D.labW (D.q - 1)) (zmodCode D.labW (D.q - 1)))
      (fun D => permMat fun p : D.Lab × D.Lab => (p.1, p.2 + p.1)) ∧
    UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D => appendCode (zmodCode D.labW (D.q ^ 2 - 1)) (zmodCode D.labW (D.q ^ 2 - 1)))
      (fun D => appendCode (zmodCode D.labW (D.q ^ 2 - 1)) (zmodCode D.labW (D.q ^ 2 - 1)))
      (fun D => permMat fun p : D.Lab2 × D.Lab2 => (p.1, p.2 + p.1)) ∧
    UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D => appendCode (appendCode (fun γ : D.Lab => packNat 1 D.labW ![γ.val]) (fun c : Option D.Lab => D.tagCode (D.xEmb c))) (zmodCode D.labW (D.q - 1)))
      (fun D => appendCode (appendCode (fun γ : D.Lab => packNat 1 D.labW ![γ.val]) (fun c : Option D.Lab => D.tagCode (D.xEmb c))) (zmodCode D.labW (D.q - 1)))
      (fun D => permMat fun p : (D.Lab × Option D.Lab) × D.Lab => (p.1, p.2 + match p.1.2 with | none => 0 | some d => p.1.1 * d)) ∧
    UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D => appendCode (appendCode (fun γ : D.Lab => packNat 1 D.labW ![γ.val])
        (fun c : Option D.Lab2 => match c with
          | none => boolAppCode (fun k : D.Lab2 => packNat 1 D.labW ![k.val]) (false, 0)
          | some k => boolAppCode (fun k : D.Lab2 => packNat 1 D.labW ![k.val]) (true, k)))
        (zmodCode D.labW (D.q ^ 2 - 1)))
      (fun D => appendCode (appendCode (fun γ : D.Lab => packNat 1 D.labW ![γ.val])
        (fun c : Option D.Lab2 => match c with
          | none => boolAppCode (fun k : D.Lab2 => packNat 1 D.labW ![k.val]) (false, 0)
          | some k => boolAppCode (fun k : D.Lab2 => packNat 1 D.labW ![k.val]) (true, k)))
        (zmodCode D.labW (D.q ^ 2 - 1)))
      (fun D => permMat fun p : (D.Lab × Option D.Lab2) × D.Lab2 => (p.1, p.2 + match p.1.2 with | none => 0 | some d => theta0Lab D p.1.1 * d)) ∧
    UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D => appendCode (fq2Code D) (fq2Code D))
      (fun D => appendCode (fq2Code D) (fq2Code D))
      (fun D => permMat fun p : D.Fq2 × D.Fq2 => (p.1, p.2 + p.1)) ∧
    UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D => appendCode (appendCode (fq2Code D) (fq2Code D)) (fq2Code D))
      (fun D => appendCode (appendCode (fq2Code D) (fq2Code D)) (fq2Code D))
      (fun D => permMat fun p : (D.Fq2 × D.Fq2) × D.Fq2 => (p.1, p.2 + p.1.1 * p.1.2)) ∧
    UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D => appendCode (fq2Code D) (fq2Code D))
      (fun D => appendCode (fq2Code D) (fq2Code D))
      (fun D => permMat fun p : D.Fq2 × D.Fq2 => (p.1, p.2 + p.1⁻¹)) ∧
    UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D => appendCode (appendCode (fq2Code D) (fq2Code D)) (fun (b : Bool) (_ : Fin 1) => b))
      (fun D => appendCode (appendCode (fq2Code D) (fq2Code D)) (fun (b : Bool) (_ : Fin 1) => b))
      (fun D => permMat fun p : (D.Fq2 × D.Fq2) × Bool =>
        let ord := fun z : D.Fq2 => ∑ i : Fin (2 * D.r * D.labW), if fq2Code D z i then 2 ^ i.val else 0
        (p.1, xor p.2 (decide (ord p.1.1 < ord p.1.2)))) ∧
    UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D => appendCode (fun a : D.Fq => D.tagCode (.inl a)) (fq2Code D))
      (fun D => appendCode (fun a : D.Fq => D.tagCode (.inl a)) (fq2Code D))
      (fun D => permMat fun p : D.Fq × D.Fq2 => (p.1, p.2 + algebraMap D.Fq D.Fq2 p.1)) ∧
    UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D => appendCode (fq2Code D) (fun a : D.Fq => D.tagCode (.inl a)))
      (fun D => appendCode (fq2Code D) (fun a : D.Fq => D.tagCode (.inl a)))
      (fun D => permMat fun p : D.Fq2 × D.Fq => (p.1, p.2 + (AdjoinRoot.modByMonicHom D.F_monic p.1).coeff 0)) ∧
    UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D => appendCode (fq2Code D) (fun (b : Bool) (_ : Fin 1) => b))
      (fun D => appendCode (fq2Code D) (fun (b : Bool) (_ : Fin 1) => b))
      (fun D => permMat fun p : D.Fq2 × Bool => (p.1, xor p.2 (decide ((AdjoinRoot.modByMonicHom D.F_monic p.1).coeff 1 = 0)))) ∧
    UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D => appendCode (fun a : D.Fq => D.tagCode (.inl a)) (fun (b : Bool) (_ : Fin 1) => b))
      (fun D => appendCode (fun a : D.Fq => D.tagCode (.inl a)) (fun (b : Bool) (_ : Fin 1) => b))
      (fun D => permMat fun p : D.Fq × Bool => (p.1, xor p.2 (decide (p.1 = 0)))) ∧
    UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D => appendCode (fq2Code D) (fun (b : Bool) (_ : Fin 1) => b))
      (fun D => appendCode (fq2Code D) (fun (b : Bool) (_ : Fin 1) => b))
      (fun D => permMat fun p : D.Fq2 × Bool => (p.1, xor p.2 (decide (p.1 = 1)))) ∧
    UniformlyImplementsOn (fun D => 2 < D.q ∧ D.p ≠ 2)
      (fun D => appendCode (fun c : Option D.Lab => D.tagCode (D.xEmb c)) (fq2Code D))
      (fun D => appendCode (fun c : Option D.Lab => D.tagCode (D.xEmb c)) (fq2Code D))
      (fun D => permMat fun p : Option D.Lab × D.Fq2 =>
        (p.1, p.2 + match p.1 with | none => 0 | some d => D.h ^ (((D.q + 1) / 2) * d.val))) ∧
    UniformlyImplementsOn (fun D => 2 < D.q ∧ D.p = 2)
      (fun D => appendCode (fun a : D.Fq => D.tagCode (.inl a)) (fq2Code D))
      (fun D => appendCode (fun a : D.Fq => D.tagCode (.inl a)) (fq2Code D))
      (fun D => permMat fun p : D.Fq × D.Fq2 =>
        let bVec : ℕ → D.Fq2 := fun i =>
          if i < D.r then algebraMap D.Fq D.Fq2 (AdjoinRoot.root D.f ^ i)
          else AdjoinRoot.root D.F * algebraMap D.Fq D.Fq2 (AdjoinRoot.root D.f ^ (i - D.r))
        let i0 := if h : ∃ i : ℕ, Algebra.trace (ZMod D.p) D.Fq2 (bVec i) ≠ 0 then Nat.find h else 0
        let c0 := bVec i0
        let root := ∑ i ∈ Finset.range (2 * D.r), ∑ j ∈ Finset.range (2 * D.r),
          if i < j then (algebraMap D.Fq D.Fq2 p.1) ^ (2 ^ i) * c0 ^ (2 ^ j) else 0
        (p.1, p.2 + root)) := by sorry

end Circuits
end GL2QFT
