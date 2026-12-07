-- Prove2me | Theorems.hex_34.hex_b4.Thm_QFTLocalOps_proposition_52
-- name    : QFTLocalOps.proposition_52
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:38:01.743381+00:00
-- url     : https://prove2.me/theorems/34b43847-a101-5bcd-93bb-bcf4c746e9ea
-- title:
--   Proposition 52 — (G1)-(G3) imply genericity
-- statement:
--   Let $\Psi$ be a Green-hyperbolic QFT whose commutator function is $E(x,y)=\tilde E(x,y)I(x,y)+H(x,y)$ (G1) with $\tilde E(\bullet,y)$ entire, $I$ the indicator (G2), $H$ vanishing if $x\notin N(y)$, and satisfying (G3). Then $\Psi$ is generic.
--
--   Differences from the source:
--   - encoding: a time-oriented, oriented, smooth, paracompact, nonempty manifold with finitely many components, metric of signature (+,−,…,−), globally hyperbolic (no closed timelike curves, compact causal hulls of compacts) → `Spacetime E M`: Hausdorff manifold modelled on a finite-dimensional real inner product space `E`, the published `WallGSL.LorentzianMetric` (signature (−,+,…,+), time orientation by a continuous timelike vector field, causal relations by piecewise C¹ causal curves) plus these conditions; reason: the published Lorentzian-metric definition uses the opposite sign convention; g ↦ −g identifies the two classes of spacetimes
--   - reading: an entire function Ẽ(•, y) on the spacetime → the spacetime manifold is the vector space E and Ẽ(•, y) is entire on it; reason: entireness needs a linear structure; the paper applies it on Minkowski space
--   - encoding: H a distribution vanishing off x ∈ N(y) → H a functional on pairs of test functions vanishing when supp h × supp f misses the closure of {x ∈ N(y)}; reason: only these values enter the kernel identity
--   - reading: (G3) for any open Y → (G3) for nonempty open Y; reason: for Y = ∅ the span is {0}
-- source:
--   J. Mandrysch, R. Simmons, M. Navascués, Causality and realizability of local operations in quantum field theory, arXiv:2607.12976v2, p. 51, Proposition 52

import Mathlib
import Definitions.hex_aa.hex_ae.Def_WallGSL_Spacetime
import Definitions.hex_c5.hex_e8.Def_QFTLocalOps_Weyl
import Definitions.hex_59.hex_d1.Def_QFTLocalOps_Spacetime
import Definitions.hex_92.hex_c1.Def_QFTLocalOps_FreeField
import Definitions.hex_0e.hex_5f.Def_QFTLocalOps_Generic

open scoped Manifold Topology ContDiff
open Set Filter MeasureTheory

namespace QFTLocalOps

/-- arXiv:2607.12976v2, Proposition 52, p. 51. Let `Ψ` be a Green-hyperbolic QFT (on a spacetime
whose manifold is the vector space `E`) with commutator function of the form
`E(x,y) = Ẽ(x,y) I(x,y) + H(x,y)` (G1), `Ẽ(•, y)` entire for every `y`, `I` the indicator (G2), `H`
a distribution vanishing if `x ∉ N(y)`, and satisfying (G3). Then `Ψ` is generic. -/
theorem proposition_52 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (st : Spacetime E E) (Ψ : FreeScalarQFT st) (Et : E → E → ℝ)
    (Hd : (E → ℝ) → (E → ℝ) → ℝ) (hG1 : Ψ.HasKernelForm Et Hd)
    (hent : ∀ y, IsEntire (fun x => Et x y)) (hG3 : HasG3 Et) :
    Ψ.IsGeneric := by sorry

end QFTLocalOps
