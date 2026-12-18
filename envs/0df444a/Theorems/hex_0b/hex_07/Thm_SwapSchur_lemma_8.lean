-- Prove2me | Theorems.hex_0b.hex_07.Thm_SwapSchur_lemma_8
-- name    : SwapSchur.lemma_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:48.565337+00:00
-- url     : https://prove2.me/theorems/0b072711-4563-5ab9-9da8-81d33deff921
-- title:
--   Lemma 8: V = span{P_π(|0⟩ ⊗ |Λ⟩)} carries the irrep (2,1^{k−1}); its (0,1)-symmetric part is one-dimensional; (I + P_(0,1))/2 has rank one on the multiplicity space
-- statement:
--   On $k+1$ qudits ($k\ge1$), with $v_0=|0\rangle\otimes|\Lambda\rangle$ and $V=\mathrm{span}\{P_\pi v_0:\pi\in S_{k+1}\}$:
--
--   1. $V$ carries the $S_{k+1}$ irrep $(2,1^{k-1})$: it lies in the $(2,1^{k-1})$-isotypic component and is an irreducible $S_{k+1}$-module;
--   2. the subspace of $V$ in which qudits $0,1$ are symmetric is one-dimensional;
--   3. if $|\omega\rangle\in V$ and $\tfrac{I+P_{(0,1)}}2|\omega\rangle=|\omega\rangle$, then $|\omega\rangle$ is a multiple of $\tfrac{I+P_{(0,1)}}2v_0$;
--   4. $\tfrac{I+P_{(0,1)}}2$ acts as a projection onto a one-dimensional subspace of $P_{(2,1^{k-1})}$: within the isotypic component its range is $\mathrm{span}\{U^{\otimes(k+1)}\tfrac{I+P_{(0,1)}}2v_0:U\in SU(d)\}$.
--
--   Differences from the source:
--   - reading: "which carries the S_{k+1} irrep corresponding to the partition (2, 1^{k−1})" → V ≤ range Π_λ, V ≠ 0, and every S_{k+1}-invariant subspace of V is 0 or V; reason: V ≅ P_{(2,1^{k−1})} as S_{k+1}-modules exactly when both hold
--   - reading: the closing note "(I + P_(0,1))/2 acts as a projection to a 1d subspace on the S_{k+1} irrep subsystem" → clause 4: range Π_λ ∩ range (I + P_(0,1))/2 = span{U^{⊗(k+1)} (I + P_(0,1))/2 v₀}; reason: basis-free form: the range is Q^d ⊗ (a line of P_λ)
--   - reading: "|ω⟩ ∝ (I + P_(0,1))/2 |0⟩ ⊗ |Λ⟩" → ω = c · (I + P_(0,1))/2 v₀ for some c ∈ ℂ; reason: the claim is about every symmetric |ω⟩ ∈ V, including ω = 0
--   - encoding: λ = (2, 1^{k−1}) on k + 1 qudits, d ≥ k → a partition lam ⊢ k + 1 with at most d rows whose row lengths are 2 :: replicate (k − 1) 1, and k ≥ 1; reason: Lean convention; such a partition exists exactly when d ≥ k and is unique, so d ≥ k needs no separate hypothesis
-- source:
--   Brahmachari, Jakab, Pfister, Marvian, arXiv:2610.02103v1, Lemma 8, p. 44

import Mathlib
import Definitions.hex_e2.hex_86.Def_SwapSchur_Basic

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace SwapSchur

open QAlgorithms.Schur

/-- **Lemma 8**, arXiv:2610.02103v1, p. 44. On `k + 1` qudits (`k ≥ 1`; `d ≥ k` follows from `λ` having `k` rows and at most `d`), with
`v₀ = |0⟩ ⊗ |Λ⟩` (`|Λ⟩ = |0 ∧ ⋯ ∧ (k − 1)⟩` on registers `1, …, k`) and
`V_{(2,1^{k−1})} = span{P_π v₀ : π ∈ S_{k+1}}`:
(i) `V` carries the `S_{k+1}` irrep `(2, 1^{k−1})`: it lies in the `(2, 1^{k−1})`-isotypic component
and is an irreducible `S_{k+1}`-module;
(ii) the subspace of `V` in which qudits `0, 1` are symmetric is one-dimensional;
(iii) every `|ω⟩ ∈ V` with `((I + P_{(0,1)})/2)|ω⟩ = |ω⟩` is a multiple of `((I + P_{(0,1)})/2) v₀`;
(iv) (closing note) `(I + P_{(0,1)})/2` acts as a rank-one projection on the multiplicity space
`P_{(2,1^{k−1})}`: within the isotypic component its range is
`span{U^{⊗(k+1)} ((I + P_{(0,1)})/2) v₀ : U ∈ SU(d)}` (`= Q^d ⊗ span{|β⟩}`). -/
theorem lemma_8 {k d : ℕ} (hk : 1 ≤ k) (lam : Partition d (k + 1))
    (hlam : lam.val.rowLens = 2 :: List.replicate (k - 1) 1) :
    let v0 : Vec (k + 1) d := fun x => if (x 0 : ℕ) = 0 then wedgeVec k d (fun i => x i.succ) else 0
    let r0 : Fin (k + 1) := 0
    let r1 : Fin (k + 1) := ⟨1, by omega⟩
    let V : Submodule ℂ (Vec (k + 1) d) :=
      Submodule.span ℂ (Set.range fun π : Equiv.Perm (Fin (k + 1)) => P (k + 1) d π *ᵥ v0)
    (V ≤ LinearMap.range (Matrix.mulVecLin (isotypicProjector lam)) ∧ V ≠ ⊥ ∧
      ∀ W : Submodule ℂ (Vec (k + 1) d), W ≤ V →
        (∀ π : Equiv.Perm (Fin (k + 1)), ∀ w ∈ W, P (k + 1) d π *ᵥ w ∈ W) → W = ⊥ ∨ W = V) ∧
    Module.finrank ℂ (V ⊓ LinearMap.range (Matrix.mulVecLin (symPair d r0 r1)) : Submodule ℂ _) = 1 ∧
    (∀ ω ∈ V, symPair d r0 r1 *ᵥ ω = ω → ∃ c : ℂ, ω = c • (symPair d r0 r1 *ᵥ v0)) ∧
    LinearMap.range (Matrix.mulVecLin (isotypicProjector lam)) ⊓
        LinearMap.range (Matrix.mulVecLin (symPair d r0 r1)) =
      Submodule.span ℂ (Set.range fun U : Matrix.specialUnitaryGroup (Fin d) ℂ =>
        tensorPow (ι := Fin (k + 1)) (U : Matrix (Fin d) (Fin d) ℂ) *ᵥ (symPair d r0 r1 *ᵥ v0)) := by sorry

end SwapSchur
