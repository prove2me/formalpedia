-- Prove2me | Theorems.hex_1d.hex_33.Thm_SmithSmolinAddExt_lemma_8
-- name    : SmithSmolinAddExt.lemma_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:23:01.302125+00:00
-- url     : https://prove2.me/theorems/1d339d9b-eb2d-5155-a3c8-62bee5d4c0ef
-- title:
--   Lemma 8: $Q^{(1)}(\mathcal T^{dep}_{(u,v)})=H(\frac12[1+\sin u\sin v])-H(\frac12[1+\cos u\cos v])$ (corrected: $\mathcal N_{(u,v)}$ degradable)
-- statement:
--   For real $u,v$ such that $\mathcal N_{(u,v)}$ is degradable,
--   $$Q^{(1)}\big(\mathcal T^{dep}_{(u,v)}\big)=H\big(\tfrac12[1+\sin u\sin v]\big)-H\big(\tfrac12[1+\cos u\cos v]\big),$$
--   $H$ the binary entropy in bits. (The paper quotes from [13] that $|\sin v|\le|\cos u|$ suffices for degradability.)
--
--   Differences from the source:
--   - encoding: Q^(1)(N) = max_φ I_c(N, φ), I_c defined through a purification (Eqs. (2), (5)) → Q1 N = supremum over density operators φ of S(N(φ)) − S(N̂(φ)), N̂ the complementary channel of the canonical isometric extension, S in bits; reason: for a purification of φ, S(AB) of the output equals S(N̂(φ)) and S(B) = S(N(φ)) (the paper's own form in Eqs. (17), (34)); any isometric extension gives the same entropies; the maximum is attained by compactness
--   - reading: C the Clifford group, the set of unitaries mapping {I, X, Y, Z} to itself under conjugation (Eq. (24)) → the 24 representatives σ·r (σ ∈ {I, X, Y, Z}, r ∈ {I, S, H, HS, SH, SHS}) of the Clifford group modulo a global phase; flag register ℂ^(Fin 4 × Fin 6); reason: 1/|C| and the flag |c⟩ need a finite set: the Clifford group has 24 elements modulo phase, and c† N(c ρ c†) c and |c⟩⟨c| do not depend on the phase representative
--   - correction: no hypothesis on (u, v) → hypothesis: N_(u,v) is degradable (WildeQIT.Degradable.IsDegradable); reason: the proof (PDF pp. 3-4) uses concavity of I_c(T^dep_(u,v), ·) (Lemma 5), which needs T^dep_(u,v), hence N_(u,v), degradable; without it the identity is false: at u = v = π/2 (|sin v| = 1 > 0 = |cos u|; N_(u,v) is complete amplitude damping) the right side is H(1) − H(1/2) = −1, while Q^(1) ≥ 0 because every pure input has I_c = 0 (numerically the maximum is 0). Excluded cases: non-degradable N_(u,v); Theorem 6 uses Lemma 8 only at degradable points (for 1 − p ≥ 3/4 every feasible (u, v) has |sin v| < cos u)
-- source:
--   Smith, Smolin, Additive extensions of a quantum channel, arXiv:0712.2471v1, Lemma 8, PDF p. 3

import Mathlib
import Definitions.hex_d0.hex_80.Def_SmithSmolinAddExt_Capacities
import Definitions.hex_8b.hex_97.Def_SmithSmolinAddExt_FlaggedExtensions
import Definitions.hex_24.hex_37.Def_SmithSmolinAddExt_Bounds
import Definitions.hex_56.hex_a3.Def_WildeQIT_Degradable_IsDegradable

/-!
Smith, Smolin, *Additive extensions of a quantum channel*, arXiv:0712.2471v1, Lemma 8, PDF p. 3.
-/

namespace SmithSmolinAddExt

open WildeQIT

/-- **Lemma 8** (arXiv:0712.2471v1, PDF pp. 3-4, corrected): "`Q^(1)(T^dep_(u,v)) =
H(½[1 + sin u sin v]) − H(½[1 + cos u cos v])`", for real `u, v` such that `N_(u,v)` is degradable
(the proof's use of concavity of `I_c`, Lemma 5, needs it; the paper quotes from [13] that
`|sin v| ≤ |cos u|` suffices). Without it the identity fails: at `u = v = π/2` the right side is
`H(1) − H(1/2) = −1` while `Q^(1) ≥ 0` (pure inputs give `I_c = 0`). -/
theorem lemma_8 (u v : ℝ) (hdeg : WildeQIT.Degradable.IsDegradable (Nuv u v)) :
    Q1 (Tdep u v) =
      WildeQIT.binaryEntropy ((1 + Real.sin u * Real.sin v) / 2) -
        WildeQIT.binaryEntropy ((1 + Real.cos u * Real.cos v) / 2) := by sorry

end SmithSmolinAddExt
