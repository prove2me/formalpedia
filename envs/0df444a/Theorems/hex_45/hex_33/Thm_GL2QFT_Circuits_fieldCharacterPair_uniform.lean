-- Prove2me | Theorems.hex_45.hex_33.Thm_GL2QFT_Circuits_fieldCharacterPair_uniform
-- name    : GL2QFT.Circuits.fieldCharacterPair_uniform
-- status  : Proved
-- author  : @marozols
-- created : 2026-12-02T09:00:15.032353+00:00
-- url     : https://prove2.me/theorems/45331004-b5ba-5b97-a59f-ba43d1a79063
-- title:
--   Uniform simultaneous multiplicative-character phases over the base and quadratic fields
-- statement:
--   Let $D$ be field data with $q>2$, and let $E=\mathbb F_{q^2}$. The labels $\alpha\in\mathbb Z/(q-1)\mathbb Z$ and $\lambda\in\mathbb Z/(q^2-1)\mathbb Z$ index the characters $\chi_\alpha$ and $\theta_\lambda$ fixed by $D$. There is one uniform family of Clifford+$T$ circuits implementing
--   $$
--   |\alpha,a;\lambda,z\rangle\longmapsto
--   \chi_\alpha(a)\theta_\lambda(z)\,|\alpha,a;\lambda,z\rangle
--   \qquad(a\in\mathbb F_q^*,\ z\in E^*).
--   $$
--   For each requested precision $k$, the Euclidean operator-norm error is at most $2^{-k}$ with clean ancillas, and the gate count is polynomial in $\log q+k$. One polynomial-time printer produces the circuits from the supplied field-data encoding and $1^k$.
--
--   This is the product of the controlled-character phase in Lemma 6.8 and its quadratic-extension counterpart. It can be reused with arbitrary, independent character and field arguments; no relation to a quadratic ratio is assumed.
--
--   **Formalization Note.** Character labels use binary exponent codes, while nonzero field elements use polynomial-basis codes. The field-element registers are retained in these encodings.
-- source:
--   C. Bruinsma, P. M. Posta, J. Stokvis, D. Grinko, M. Ozols, Quantum Fourier transform toolbox, https://arxiv.org/html/2608.28573v2, §6.4.1, Lemma 6.8 and (108); §6.5.1, Definition 6.17 and (136)–(137); §6.5.3, Lemma 6.29. The mission uses the earlier numbering Definition 6.18, (151)–(152).

import Definitions.hex_fb.hex_ef.Def_GL2QFT_Circuits_BranchOutputOperands
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.BranchOutputOperands

theorem GL2QFT.Circuits.fieldCharacterPair_uniform :
    UniformlyImplementsOn (fun D => 2 < D.q) charCode charCode
      (fun D => Matrix.diagonal (charPhase D)) := by sorry
