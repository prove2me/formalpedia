-- Prove2me | Theorems.hex_0f.hex_14.Thm_QFTLocalOps_lemma_60
-- name    : QFTLocalOps.lemma_60
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:38:17.362478+00:00
-- url     : https://prove2.me/theorems/0f140a86-7cee-5fbf-89e7-af3fe7a66f54
-- title:
--   Lemma 60 — (G1) and (G3) imply two-site genericity
-- statement:
--   Let $\Phi$ be a scalar QFT whose commutator function has the form (G1)-(G2), $E=\tilde EI+H$ with $\tilde E(\bullet,y)$ entire, and satisfies (G3). Then $\Phi$ is two-site generic.
--
--   Differences from the source:
--   - encoding: a time-oriented, oriented, smooth, paracompact, nonempty manifold with finitely many components, metric of signature (+,−,…,−), globally hyperbolic (no closed timelike curves, compact causal hulls of compacts) → `Spacetime E M`: Hausdorff manifold modelled on a finite-dimensional real inner product space `E`, the published `WallGSL.LorentzianMetric` (signature (−,+,…,+), time orientation by a continuous timelike vector field, causal relations by piecewise C¹ causal curves) plus these conditions; reason: the published Lorentzian-metric definition uses the opposite sign convention; g ↦ −g identifies the two classes of spacetimes
--   - reading: an entire function Ẽ(•, y) on the spacetime → the spacetime manifold is the vector space E and Ẽ(•, y) is entire on it; reason: entireness needs a linear structure; the paper applies it on Minkowski space
--   - encoding: H a distribution vanishing off x ∈ N(y) → H a functional on pairs of test functions vanishing when supp h × supp f misses the closure of {x ∈ N(y)}; reason: only these values enter the kernel identity
--   - reading: (G3) for any open Y → (G3) for nonempty open Y; reason: for Y = ∅ the span is {0}
-- source:
--   J. Mandrysch, R. Simmons, M. Navascués, Causality and realizability of local operations in quantum field theory, arXiv:2607.12976v2, p. 53, Lemma 60

import Mathlib
import Definitions.hex_aa.hex_ae.Def_WallGSL_Spacetime
import Definitions.hex_c5.hex_e8.Def_QFTLocalOps_Weyl
import Definitions.hex_59.hex_d1.Def_QFTLocalOps_Spacetime
import Definitions.hex_92.hex_c1.Def_QFTLocalOps_FreeField
import Definitions.hex_0e.hex_5f.Def_QFTLocalOps_Generic

open scoped Manifold Topology ContDiff
open Set Filter MeasureTheory

namespace QFTLocalOps

/-- arXiv:2607.12976v2, Lemma 60, p. 53. Let `Φ` be a scalar QFT (on a spacetime whose manifold is
the vector space `E`, so that entire functions make sense) whose commutator function satisfies
(G1) — `E(x,y) = Ẽ(x,y) I(x,y) + H(x,y)` with `Ẽ(•, y)` entire, `I` as in (G2) and `H` vanishing
off `x ∈ N(y)` — and (G3). Then `Φ` is two-site generic. -/
theorem lemma_60 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (st : Spacetime E E) (Φ : FreeScalarQFT st) (Et : E → E → ℝ)
    (Hd : (E → ℝ) → (E → ℝ) → ℝ) (hG1 : Φ.HasKernelForm Et Hd)
    (hent : ∀ y, IsEntire (fun x => Et x y)) (hG3 : HasG3 Et) :
    Φ.IsTwoSiteGeneric := by sorry

end QFTLocalOps
