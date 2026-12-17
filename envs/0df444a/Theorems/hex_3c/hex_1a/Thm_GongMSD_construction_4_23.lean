-- Prove2me | Theorems.hex_3c.hex_1a.Thm_GongMSD_construction_4_23
-- name    : GongMSD.construction_4_23
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:25:58.449952+00:00
-- url     : https://prove2.me/theorems/3c1abeab-8327-5097-a58a-eea09df486b8
-- title:
--   Construction 4.23 — $8CCS\to1CCS$ at $d=2$: transversal CCS on the binarized $\mathbb F_8$ RS code (76)
-- statement:
--   For every $\alpha\in\mathbb F_8$ with $\alpha^3=\alpha+1$, the matrix (76) $((0,\alpha,\dots,\alpha^6,1);(1,\dots,1))$ is an X-generator matrix with one logical row and Z-distance $2$. Binarized in the self-dual normal basis (46), applying $CCS=\mathrm{diag}(i^{x_1x_2x_3})$ to the three qubits of every physical qudit multiplies $|\sum_az_ag_a\rangle$ by $i^{L(x)}$ with $L(x)=x_1x_2x_3-x_1x_2-x_1x_3-x_2x_3+x_1+x_2+x_3$, the exponent of $CCS_{123}CS^\dagger_{12}CS^\dagger_{13}CS^\dagger_{23}S_1S_2S_3$ on the logical qubits $x$, with no dependence on the stabilizer wires; and $(X_1X_2X_3)CCS^\dagger_{123}(X_1X_2X_3)=-i\,CCS_{123}CS^\dagger_{12}CS^\dagger_{13}CS^\dagger_{23}S_1S_2S_3$.
--
--   Differences from the source:
--   - reading: distance $d$ of the protocol (title) → the Z-distance `zDistance` (Proposition 3.2: least weight of $v\perp\mathcal G_0$, $v\not\perp\mathcal G$); reason: p. 3 defines the distance as the number of faulty inputs needed for an undetected logical failure; X errors are twirled away (Prop. 3.3)
--   - encoding: $\mathbb F_8=\mathbb F_2(\alpha)$, $\alpha^3=\alpha+1$ → every $\alpha\in$ `GaloisField 2 3` with $\alpha^3=\alpha+1$; reason: all such roots are Frobenius conjugates; the statement holds for the paper's root
--   - reading: "this logical action is … (with no action between any stabilizer row and logical row)" via the gadgetized $[[56,3,2]]$ code mod 16 → the exponent of transversal CCS equals $L$ of the logical bits exactly (computed directly on the binarized code); reason: the gadget only re-expresses CCS through $\sqrt T$ gates; the direct computation (evidence/chk_43_423.py) gives $L$ exactly, which contains the printed claim
--   - reading: title "$8CCS\to1CCS$" → the logical gate is $CCS^\dagger$ up to Paulis and a global phase (both atoms as printed); reason: the text's own conclusion
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, Construction 4.23, p. 36

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

/-- **Construction 4.23** (`8CCS → 1CCS` at `d = 2`; arXiv:2608.09727v1, p. 36). For every `α ∈ F_8`
with `α³ = α + 1`, the matrix (76) is an X-generator matrix with one logical row and Z-distance `2`;
binarized in the basis (46), `CCS = diag(i^{x₁x₂x₃})` on the three qubits of every physical qudit
multiplies `|Σ_a z_a g_a⟩` by `i^{L(x)}`, `L(x) = x₁x₂x₃ - x₁x₂ - x₁x₃ - x₂x₃ + x₁ + x₂ + x₃`, the
exponent of `CCS₁₂₃CS†₁₂CS†₁₃CS†₂₃S₁S₂S₃` on the logical qubits, with no action on the stabilizer
wires; and `(X₁X₂X₃)CCS†₁₂₃(X₁X₂X₃) = -i CCS₁₂₃CS†₁₂CS†₁₃CS†₂₃S₁S₂S₃`. -/
theorem construction_4_23 (α : BinField 3) (hα : α ^ 3 = α + 1) :
    let L : (Fin 3 → ZMod 2) → ZMod 4 := fun x =>
      liftBit 4 (x 0 * x 1 * x 2) - liftBit 4 (x 0 * x 1) - liftBit 4 (x 0 * x 2) -
        liftBit 4 (x 1 * x 2) + liftBit 4 (x 0) + liftBit 4 (x 1) + liftBit 4 (x 2)
    IsXGenerator (mat423 α) 1 ∧ zDistance (mat423 α) 1 = 2 ∧
      (∀ w : Fin 2 × Fin 3 → ZMod 2,
        binExponent 4 (basis46 α) (fun b => liftBit 4 (b 0 * b 1 * b 2)) (mat423 α) w =
          L fun j => w (0, j)) ∧
      pauliX (fun _ => 1) * phaseGate 4 (fun x : Fin 3 → ZMod 2 => -liftBit 4 (x 0 * x 1 * x 2)) *
          pauliX (fun _ => 1) = (-Complex.I) • phaseGate 4 L := by sorry

end GongMSD
