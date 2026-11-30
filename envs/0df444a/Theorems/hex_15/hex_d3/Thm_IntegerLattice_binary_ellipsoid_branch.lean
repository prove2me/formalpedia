-- Prove2me | Theorems.hex_15.hex_d3.Thm_IntegerLattice_binary_ellipsoid_branch
-- name    : IntegerLattice.binary_ellipsoid_branch
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-27T19:07:24.771453+00:00
-- url     : https://prove2.me/theorems/15d35824-54b5-4d14-a650-795d18a7ee47
-- title:
--   A binary ellipsoid step returning a nearby integer query or a bounded family of integer slices
-- statement:
--   From a rational positive definite ellipsoid and rational center in dimension n, a single finite binary realizer computes integral unimodular coordinate changes, an explicitly rounded integer point, and a slab index. It either certifies a nearby integer query and a determinant lower bound or covers every lattice point of the ellipsoid by O(n 2^(3n)) parallel integer slices. The coordinate bit heights are at most 2^(20(n+2))(s+1) and the running time is polynomial in the same scale.
-- source:
--   Koana and Kumabe, High-Multiplicity Bin Packing is FPT, Lemma 5. A bit-level implementation of the ellipsoid lattice dichotomy using LLL in a rational approximation to the current metric.

import Definitions.hex_f4.hex_9b.Def_EdgeSublinearMWIS_Main_BinaryOracleImplementation
open Matrix OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack
open EdgeSublinearMWIS.Main.GLS EllipsoidRounding EllipsoidIteration

namespace IntegerLattice

theorem binary_ellipsoid_branch :
    ∃ (F : SignedMatrix×SignedVector → (Bool×(SignedVector×SignedWords))×(SignedMatrix×SignedMatrix))
      (R : Realizer F) (P : Polynomial ℕ),
    ∀ (k s : ℕ) (A : Matrix (Fin (k+1)) (Fin (k+1)) ℚ) (c : Fin (k+1)→ℚ),
      (realShape A).PosDef → (∀ i j,(A i j).num.natAbs ≤ 2^s ∧ (A i j).den ≤ 2^s) →
      (∀ i,(c i).num.natAbs ≤ 2^s ∧ (c i).den ≤ 2^s) →
      let n:=k+1
      let M:=fun (a : Matrix (Fin n) (Fin n) ℚ)=>List.ofFn fun i=>List.ofFn fun j=>codeWords (rationalCode (a i j))
      let v:=fun (x : Fin n→ℚ)=>List.ofFn fun i=>codeWords (rationalCode (x i))
      let lift:=fun (U : Matrix (Fin n) (Fin n) ℤ)=>(Int.castRingHom ℚ).mapMatrix U
      let bound:=2^(20*(n+2))*(s+1)
      let h:=(n*2^(3*n+4):ℕ)
      ∃ (U V : Matrix (Fin n) (Fin n) ℤ) (flag : Bool),
        let o:=lift V *ᵥ c
        let p:=U *ᵥ (fun i=>round (o i))
        U*V=1 ∧ V*U=1 ∧
        (∀ i j,(lift U i j).num.natAbs ≤ 2^bound ∧ (lift U i j).den ≤ 2^bound) ∧
        (∀ i j,(lift V i j).num.natAbs ≤ 2^bound ∧ (lift V i j).den ≤ 2^bound) ∧
        F (M A,v c)=((flag,v (fun i=>(p i:ℚ)),codeWords (rationalCode (⌊o (Fin.last k)⌋:ℤ))),M (lift U),M (lift V)) ∧
        R.time (M A,v c) ≤ P.eval bound ∧
        (if flag then ∀ z : Fin n→ℤ,let d:=(fun i=>((U *ᵥ z) i:ℝ))-Cast.realVector c
                      d ⬝ᵥ ((realShape A)⁻¹ *ᵥ d) ≤ 1 →
                      z (Fin.last k) ∈ Finset.Icc (⌊o (Fin.last k)⌋-(h:ℤ)) (⌊o (Fin.last k)⌋+(h:ℤ))
         else let d:=Cast.realVector c-(fun i=>(p i:ℝ))
              d ⬝ᵥ ((realShape A)⁻¹ *ᵥ d) ≤ (stepAccuracy n:ℝ)^2 ∧ 1 ≤ Real.sqrt (realShape A).det) := by sorry

end IntegerLattice
