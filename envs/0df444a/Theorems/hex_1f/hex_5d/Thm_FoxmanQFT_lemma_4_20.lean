-- Prove2me | Theorems.hex_1f.hex_5d.Thm_FoxmanQFT_lemma_4_20
-- name    : FoxmanQFT.lemma_4_20
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:19:01.501682+00:00
-- url     : https://prove2.me/theorems/1f5dd1d1-5278-58b2-8c72-c9835c37e98c
-- title:
--   Lemma 4.20 — Schur inner product of two diagrams via the closure
-- statement:
--   For any two partition diagrams $D,E$ with $n$ columns and any $d\in\mathbb Z_{\ge0}$,
--   $$\langle D,E\rangle^{\mathrm{op}}_{\mathbf S}=d^{\,\mathrm{cc}(\mathrm{cl}(D^{\mathrm{op}}E))},$$
--   where $\mathrm{cl}(D^{\mathrm{op}}E)$ is the stack of $D^{\mathrm{op}}$ over $E$ with node $k$ identified with $k'$ for all $k$, and $\mathrm{cc}$ counts its connected components.
--
--   Differences from the source:
--   - reading: cc(cl(D^op E)) → components of the three-row stack with rows 0 and 2 identified, middle vertices included; reason: the closure is taken of the stacked diagram before the middle row is removed
-- source:
--   Foxman, Nehoran, Ding, Efficient Quantum Fourier Transforms For Semisimple Algebras, arXiv:2605.05337v2, Lemma 4.20, p. 28

import Definitions.hex_2d.hex_e7.Def_FoxmanQFT_Diagrams

namespace FoxmanQFT

open SemisimpleQFT

/-- Lemma 4.20 (arXiv:2605.05337v2, p. 28): for any two partition diagrams `D, E` with `n` columns
and any `d`, `⟨D, E⟩^op_S = Tr(S(D)† S(E)) = d^{cc(cl(D^op E))}`, where `cl(D^op E)` is the stack of
`D^op` over `E` with the node `k` identified with `k'` for every `k ∈ [n]`, and `cc` counts its
connected components. -/
theorem lemma_4_20 {n : ℕ} (d : ℕ) (D E : Diagram n) :
    Matrix.trace ((schurDiagram d D).conjTranspose * schurDiagram d E) =
      (d : ℂ) ^ ccClosure D E := by sorry

end FoxmanQFT
