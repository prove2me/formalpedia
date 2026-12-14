-- Prove2me | Theorems.hex_36.hex_9d.Thm_DepthOneCSS_steane_example
-- name    : DepthOneCSS.steane_example
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:14:28.758609+00:00
-- url     : https://prove2.me/theorems/369d4748-c87c-51e3-953a-14ce9e32ad8f
-- title:
--   Steane example — a kernel Z check on four copies of a seed X check keeps transversal $\sqrt X$
-- statement:
--   Couple the Steane code without twist to one kernel qubit per seed qubit ($M=I$), impose one kernel Z check on the four copies of a seed X check $c$ (kernel $\mathrm{CSS}(\langle c\rangle^\perp,\langle c\rangle)$), and apply $\sqrt X$ to these four copies and to the other three seed qubits. The check, carried through the coupling, is unchanged and anticommutes with exactly four of the seven rotations; their factors $iX$ multiply to $X$ on the four copies, which is an X stabilizer of the coupled code; and the layer preserves the code and implements the same logical gate as transversal $\sqrt X$ on the seed.
--
--   Differences from the source:
--   - generalization: 'a seed X check' (not specified) → every weight-four c ∈ S_X of the Steane code; reason: each of the three generating checks is such a c; the statement covers whichever check is meant
--   - encoding: the Steane code → qubits i = 1..7 labelled by the nonzero vectors of 𝔽₂³, S_X = S_Z spanned by {i : μ·i = 1}; reason: the paper does not fix a labelling; the statement holds for every weight-four X stabilizer of this standard presentation
-- source:
--   arXiv:2610.06730v1, Steane example (Appendix A 6, PDF 18), p. 18

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling
import Definitions.hex_b4.hex_b5.Def_DepthOneCSS_Carbon

set_option autoImplicit false

open Finset Matrix Complex

namespace DepthOneCSS

/-- Steane example (Appendix A 6, p. 18). Couple the Steane code without twist to one kernel
qubit per seed qubit (`M = I`, kernel qubit `i` the copy of seed qubit `i`), impose one kernel
Z check on the four copies of a seed X check `c`, and apply `√X` to these four copies and to the
other three seed qubits. The check anticommutes with four of the seven rotations, their factors
`iX` multiply to the X stabilizer on the four copies, and the layer preserves the code and
implements the same logical gate as transversal `√X` on the seed. -/
theorem steane_example (c : BVec (Fin 7)) (hc : c ∈ steane.SX) (hw : wt c = 4) :
    let K : CSSCode (Fin 7) :=
      ⟨perp (Submodule.span (ZMod 2) {c}), Submodule.span (ZMod 2) {c}⟩
    let L : Fin 7 → Finset (Fin 7 ⊕ Fin 7) :=
      fun i => if c i = 1 then {Sum.inr i} else {Sum.inl i}
    opW (1 : Matrix (Fin 7) (Fin 7) (ZMod 2)) 0 * pauliZ (inrVec c : BVec (Fin 7 ⊕ Fin 7)) *
        (opW (1 : Matrix (Fin 7) (Fin 7) (ZMod 2)) 0)ᴴ = pauliZ (inrVec c : BVec (Fin 7 ⊕ Fin 7)) ∧
    (univ.filter fun i => (inrVec c : BVec (Fin 7 ⊕ Fin 7)) ⬝ᵥ ind (L i) = 1).card = 4 ∧
    (((List.finRange 7).filter fun i => (inrVec c : BVec (Fin 7 ⊕ Fin 7)) ⬝ᵥ ind (L i) = 1).map
        fun i => I • pauliX (ind (L i))).prod = pauliX (inrVec c : BVec (Fin 7 ⊕ Fin 7)) ∧
    (inrVec c : BVec (Fin 7 ⊕ Fin 7)) ∈ (coupledCode steane K 1 0).SX ∧
    (∀ ψ ∈ coupledSpace steane K 1 0,
      (List.ofFn fun i => sqrtXParity (L i)).prod *ᵥ ψ ∈ coupledSpace steane K 1 0) ∧
    ∀ ψ ∈ codeSpace steane, ∀ χ ∈ codeSpace K,
      (List.ofFn fun i => sqrtXParity (L i)).prod *ᵥ (opW 1 0 *ᵥ tensorVec ψ χ) =
        opW 1 0 *ᵥ tensorVec ((List.ofFn fun i : Fin 7 => sqrtXParity {i}).prod *ᵥ ψ) χ := by sorry

end DepthOneCSS
