-- Prove2me | Theorems.hex_33.hex_c3.Thm_Werner2Copy_lemma_3_4
-- name    : Werner2Copy.lemma_3_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:14:55.601487+00:00
-- url     : https://prove2.me/theorems/33c3a27f-176c-5fa7-9665-9741d928e2f7
-- title:
--   Lemma 3.4 — second variation: identity (19) for $\|D\mathcal Q_V[W]\|_{HS}^2$ and the bound (20) by $\langle W,(2I_{V^\perp}-K_V)W\rangle_{\mathcal K}$
-- statement:
--   For any Hilbert–Schmidt orthonormal pair $V=(V_1,V_2)\in\mathcal K$ and any $W\in V^\perp$,
--
--   $$
--   \|D\mathcal Q_V[W]\|_{HS}^2=\tfrac12\Big(3\|W\|_{\mathcal K}^2+\|U_V^*U_W\|_2^2-\langle W,S_V^*S_VW\rangle_{\mathcal K}-\langle S_VV,S_WW\rangle_{\mathcal K}\Big)\tag{19}
--   $$
--
--   $$
--   \le\langle W,(2I_{V^\perp}-K_V)W\rangle_{\mathcal K}=2\|W\|_{\mathcal K}^2-\langle W,S_V^*S_VW\rangle_{\mathcal K}.\tag{20}
--   $$
--
--   All three clauses are stated: the identity (19) and the identity in (20) as equalities of complex numbers, and the inequality between real numbers.
--
--   Differences from the source:
--   - encoding: $Q_V$, $DQ_V[W]$ as operators on $\mathbb C^2\vee\mathbb C^2$ and $\langle A,B\rangle_{HS}=\mathrm{Tr}(A^*B)$ on that subspace → maps on all of $\mathbb C^2\otimes\mathbb C^2$, with $\langle A,B\rangle_{HS}=\sum_\xi\langle A\xi,B\xi\rangle$ over the orthonormal basis $\xi_{11},\xi_{12},\xi_{22}$ of $\mathbb C^2\vee\mathbb C^2$ (`hsInnerSym`, `hsNormSqSym`); reason: the HS inner product of the restrictions is basis independent; this is the basis of the paper's proof (p. 10), so only values on $\mathbb C^2\vee\mathbb C^2$ enter
--   - encoding: the inequality in (20) between real quantities → `hsNormSqSym (DQ V W) ≤ (innerK W (2 • W - KV V W)).re`; reason: the quadratic form of the Hermitian operator $2I_{V^\perp}-K_V$ is real
--   - encoding: "orthonormal pair" → `IsHSOrthonormal V` ($\mathrm{Tr}(V_i^*V_j)=\delta_{ij}$); reason: orthonormality in $\mathcal K$ is Hilbert–Schmidt orthonormality (p. 7)
--   - encoding: pairs $V=(V_1,V_2)$ indexed by $1,2$ → `KSp d = Fin 2 → Matrix (Fin d) (Fin d) ℂ`, indices $0,1$; $S_V^*$ written explicitly as $Z\mapsto(V_iZ_1+Z_2V_i)_i$; reason: re-indexing; the explicit formula is the adjoint of $S_V$ for $\langle\cdot,\cdot\rangle_K$
-- source:
--   Fu, Gao, Park, A solution to 2-copy distillability of Werner states, arXiv:2607.21367v3, Lemma 3.4, p. 11

import Mathlib
import Definitions.hex_d3.hex_40.Def_WernerTwoCopy_Inner
import Definitions.hex_f3.hex_ed.Def_Werner2Copy_FourFactor
import Definitions.hex_60.hex_b4.Def_Werner2Copy_K
import Definitions.hex_58.hex_48.Def_Werner2Copy_QV

open Matrix
open scoped ComplexOrder

namespace Werner2Copy

/-- **Lemma 3.4** (second variation), arXiv:2607.21367v3, p. 11. For any Hilbert–Schmidt orthonormal
pair `V = (V1, V2)` and any `W ∈ V⊥`,
`‖DQ_V[W]‖_HS² = ½(3‖W‖_K² + ‖U_V* U_W‖₂² − ⟨W, S_V* S_V W⟩_K − ⟨S_V V, S_W W⟩_K)` (Eq. (19))
`≤ ⟨W, (2 I_{V⊥} − K_V) W⟩_K = 2‖W‖_K² − ⟨W, S_V* S_V W⟩_K` (Eq. (20)).
The identity (19) and the identity in (20) are stated in `ℂ`; the inequality compares the real part
of the (real) quadratic form. -/
theorem lemma_3_4 (d : ℕ) (V W : KSp d) (hVo : IsHSOrthonormal V) (hW : innerK V W = 0) :
    (hsNormSqSym (DQ V W) : ℂ) =
        (1 / 2 : ℂ) * (3 * normSqK W + WernerTwoCopy.frobSq ((UV V)ᴴ * UV W) - innerK W (SOpAdj V (SOp V W)) -
          innerK (SOp V V) (SOp W W)) ∧
      hsNormSqSym (DQ V W) ≤ (innerK W ((2 : ℂ) • W - KV V W)).re ∧
      innerK W ((2 : ℂ) • W - KV V W) = 2 * normSqK W - innerK W (SOpAdj V (SOp V W)) := by sorry

end Werner2Copy
