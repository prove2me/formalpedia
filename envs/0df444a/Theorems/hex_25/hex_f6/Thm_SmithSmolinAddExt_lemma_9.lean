-- Prove2me | Theorems.hex_25.hex_f6.Thm_SmithSmolinAddExt_lemma_9
-- name    : SmithSmolinAddExt.lemma_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:21:54.036977+00:00
-- url     : https://prove2.me/theorems/25f6e57c-7887-505a-b4a2-f4874fad4531
-- title:
--   Lemma 9: tracing out the flag of $\mathcal T^{dep}_{(u,v)}$ gives the depolarizing channel $\mathcal N_{p(u,v)}$, $p(u,v)=1-\cos^2\frac u2\cos^2\frac v2$
-- statement:
--   For all real $u,v$ and every operator $\rho$ on a qubit,
--   $$\mathrm{Tr}_2\,\mathcal T^{dep}_{(u,v)}(\rho)=\mathcal N_{p(u,v)}(\rho),\qquad p(u,v)=1-\cos^2(u/2)\cos^2(v/2),$$
--   where $\mathrm{Tr}_2$ traces out the flag and $\mathcal N_p(\rho)=(1-p)\rho+\frac p3(X\rho X+Y\rho Y+Z\rho Z)$.
--
--   Differences from the source:
--   - reading: C the Clifford group, the set of unitaries mapping {I, X, Y, Z} to itself under conjugation (Eq. (24)) → the 24 representatives σ·r (σ ∈ {I, X, Y, Z}, r ∈ {I, S, H, HS, SH, SHS}) of the Clifford group modulo a global phase; flag register ℂ^(Fin 4 × Fin 6); reason: 1/|C| and the flag |c⟩ need a finite set: the Clifford group has 24 elements modulo phase, and c† N(c ρ c†) c and |c⟩⟨c| do not depend on the phase representative
--   - encoding: Tr₂ T^dep_(u,v)(ρ) = N_{p(u,v)}(ρ), ρ an input state → equality of matrices for every operator ρ, with N_p written as its formula (1 − p)ρ + (p/3)(XρX + YρY + ZρZ); reason: both sides are linear in ρ, so equality on states and on all operators are equivalent; the formula is the definition of N_p (Section IV.A), and p(u, v) ∈ [0, 1]
-- source:
--   Smith, Smolin, Additive extensions of a quantum channel, arXiv:0712.2471v1, Lemma 9, PDF p. 4

import Mathlib
import Definitions.hex_8b.hex_97.Def_SmithSmolinAddExt_FlaggedExtensions
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace

/-!
Smith, Smolin, *Additive extensions of a quantum channel*, arXiv:0712.2471v1, Lemma 9, PDF p. 4.
-/

namespace SmithSmolinAddExt

open WildeQIT

/-- **Lemma 9** (arXiv:0712.2471v1, PDF p. 4, Eq. (35)): "`Tr₂ T^dep_(u,v)(ρ) = N_{p(u,v)}(ρ)`, where
`p(u, v) = 1 − cos²(u/2) cos²(v/2)`." For all real `u, v` and every operator `ρ` on a qubit;
`Tr₂` is the partial trace over the flag and `N_p(ρ) = (1 − p)ρ + (p/3)(XρX + YρY + ZρZ)`. -/
theorem lemma_9 (u v : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    WildeQIT.partialTraceRight ((Tdep u v).apply ρ) =
      depolarizingMap (1 - Real.cos (u / 2) ^ 2 * Real.cos (v / 2) ^ 2) ρ := by sorry

end SmithSmolinAddExt
