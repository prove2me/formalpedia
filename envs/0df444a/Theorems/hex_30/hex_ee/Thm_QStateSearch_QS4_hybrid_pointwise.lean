-- Prove2me | Theorems.hex_30.hex_ee.Thm_QStateSearch_QS4_hybrid_pointwise
-- name    : QStateSearch.QS4.hybrid_pointwise
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:46:42.200802+00:00
-- url     : https://prove2.me/theorems/30eeaf6a-9a58-5479-94e5-71de9091798a
-- title:
--   Hybrid bound for a fixed prover: $|\mathrm{Acc}_{R_\psi}-\mathrm{Acc}_I|\le\sum_t 2\sqrt{u_t}$
-- statement:
--   Fix a classical-message verifier $V$ on the register $\{0,1\}\times[D]\times W$, a deterministic classical prover $P$ and a unit vector $\psi\in\mathbb C^D$. For a query slot $t$ (numbered from $0$) let $\varphi_{t,h}$ be the unnormalized verifier vector just before query $t$ on the branch with public transcript $h$ in the identity-prefix execution (all earlier queries are the identity), and let
--
--   $$u_t(\psi,P)=\sum_{h\ \text{consistent with } P}\ \sum_{c,w}\Big|\sum_i\overline{\psi_i}\,\varphi_{t,h}(c,i,w)\Big|^2$$
--
--   be the total overlap of the oracle-input register with $|\psi\rangle$ before query $t$. Then
--
--   $$\big|\mathrm{Acc}_{R_\psi}(V,P)-\mathrm{Acc}_I(V,P)\big|\le\sum_{t<q}2\sqrt{u_t(\psi,P)},$$
--
--   where $q$ is the number of query slots.
--
--   This is the per-$\psi$ hybrid argument of the proof of Theorem 4: the hybrids $\Omega_t$ (first $t$ queries use $I$, the rest $R_\psi$) differ at one query slot, and two consecutive hybrids have acceptance probabilities differing by at most the trace distance $2\sqrt{u(1-u)}\le2\sqrt u$ of the two final pure states.
--
--   **Formalization Note.** The overlap is `overlap ψ (prefixBranch V.steps t V.init [] h)`, summed over the identity-prefix transcripts `h` with `consistent P V.steps [] h`; the factor $\|\varphi_{t,h}\|^2\langle\psi|\rho_{t,h}|\psi\rangle$ is exactly this overlap.
-- source:
--   Barhoush, Quantum State Search with Classical Interactive Advice, arXiv:2610.25657 (STOC 2027 submission #1334), proof of Theorem 4, paragraphs 2-4, p.13 (hybrid argument, one-query bound 2*sqrt(u(1-u)) <= 2*sqrt(u), telescoping).

import Mathlib
import Definitions.hex_17.hex_21.Def_QStateSearch_Verifier
import Definitions.hex_65.hex_55.Def_QStateSearch_numQueries
import Definitions.hex_f1.hex_4f.Def_QStateSearch_AccW
import Definitions.hex_93.hex_d1.Def_QStateSearch_refl
import Definitions.hex_54.hex_60.Def_QStateSearch_overlap
import Definitions.hex_83.hex_65.Def_QStateSearch_consistent
import Definitions.hex_2b.hex_8c.Def_QStateSearch_prefixBranch
import Definitions.hex_74.hex_3a.Def_QStateSearch_prefixTranscripts
open Matrix

namespace QStateSearch.QS4

theorem hybrid_pointwise {D : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (V : Verifier D W) (P : Prover) (ψ : EuclideanSpace ℂ (Fin D)) (hψ : ‖ψ‖ = 1) :
    |AccW V (refl ψ) P - AccW V 1 P| ≤
      ∑ s ∈ Finset.range (numQueries V), 2 * Real.sqrt (∑ h ∈ prefixTranscripts V.steps s [],
        if consistent P V.steps [] h then overlap ψ (prefixBranch V.steps s V.init [] h) else 0) := by sorry

end QStateSearch.QS4
