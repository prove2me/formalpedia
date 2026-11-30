-- Prove2me | Theorems.hex_2b.hex_44.Thm_LindbladTolerant_Testing_PROT_binary_flag_protocol
-- name    : LindbladTolerant.Testing.PROT.binary_flag_protocol
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:31:57.451969+00:00
-- url     : https://prove2.me/theorems/2b44d450-7c47-5a50-a113-c4be17b18a2e
-- title:
--   Binary-flag oracle circuits are admissible protocols with an explicit Born law
-- statement:
--   This lemma packages a fixed-length adaptive circuit with binary outcomes as a protocol of the testing model (Section 2.4).
--
--   Let $S$ be the $n$-qubit system and let $\mathsf{Mem}\times\mathsf{Slot}$ be a finite memory. Fix the following data:
--
--   1. a number of calls $M$ and a duration $t\ge0$ per call;
--   2. an initial density matrix $\rho_0$ on $S\otimes\mathsf{Mem}\otimes\mathsf{Slot}$;
--   3. for every Boolean history $h$, two completely positive maps $F_{h,0},F_{h,1}$ on $S\otimes\mathsf{Mem}\otimes\mathsf{Slot}$ whose sum is trace preserving, $\operatorname{Tr}F_{h,0}(X)+\operatorname{Tr}F_{h,1}(X)=\operatorname{Tr}X$;
--   4. for every flag string $f\in\{0,1\}^M$, an effect $0\preceq E_f\preceq I$ on $\mathsf{Slot}$.
--
--   Then there is an admissible protocol with outcome space $\mathbb N$ that makes exactly $M$ calls, each of duration $t$, so that its total time is at most any $T\ge Mt$. For every generator $\mathcal L$ with $e^{t\mathcal L}$ completely positive and every answer $b$,
--
--   $$\Pr[\text{output}=b]=\sum_{f\in\{0,1\}^M}\operatorname{Tr}\Big[\big(I_{S\otimes \mathsf{Mem}}\otimes E_f^{(b)}\big)\,\rho_f\Big],\qquad E^{(\mathrm{yes})}_f=E_f,\ E^{(\mathrm{no})}_f=I-E_f,$$
--
--   where $\rho_f$ is defined by the recursion
--
--   $$\rho_{\emptyset}=\rho_0,\qquad \rho_{f_{<j}f_j}=F_{f_{<j},f_j}\big((e^{t\mathcal L}\otimes\mathrm{Id})(\rho_{f_{<j}})\big).$$
--
--   In words, $\rho_f$ is the unnormalized post-measurement state after flag history $f$. The instrument of call $j$ measures the flag $f_j$ with Kraus data $F_{f_{<j},f_j}$.
--
--   This is the generic bridge between explicit flag-and-store algorithms (such as Algorithm 1) and the measure-theoretic protocol semantics `outputProbability`.
--
--   **Formalization Note** The protocol uses the two-point dominating measure $\tfrac12(\delta_0+\delta_1)$ on $\mathbb N$ with branch densities $2F_{h,b}$ (zero for outcomes $\ge2$). The memory register is reindexed to `Fin (card (Mem × Slot))`. The lift $I\otimes E$ is written entrywise.
-- source:
--   Bao–Cai–Shang, Optimal Tolerant Testing of Lindbladian Dissipation, STOC 2027 #238, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/238.pdf, Section 2.4 (testing model) and Algorithm 1, p.26; realization step in the proof of Theorem 5.1, pp.27-28

import Definitions.hex_49.hex_66.Def_LindbladTolerant_Testing_protocols

set_option autoImplicit false
open scoped ComplexOrder Matrix BigOperators

namespace LindbladTolerant.Testing.PROT

theorem binary_flag_protocol {n : ℕ} {Mem Slot : Type} [Fintype Mem] [DecidableEq Mem]
    [Nonempty Mem] [Fintype Slot] [DecidableEq Slot] [Nonempty Slot]
    (M : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (init : Op (Qubits n × (Mem × Slot))) (hinit : IsDensity init)
    (F : List Bool → Bool → Super (Qubits n × (Mem × Slot)) (Qubits n × (Mem × Slot)))
    (hF : ∀ h b, IsCP (F h b))
    (hTP : ∀ (h : List Bool) (x : Op (Qubits n × (Mem × Slot))),
      (applySuper (F h false) x).trace + (applySuper (F h true) x).trace = x.trace)
    (E : (Fin M → Bool) → Op Slot) (hE0 : ∀ f, (E f).PosSemidef)
    (hE1 : ∀ f, (1 - E f).PosSemidef) :
    ∃ p : Protocol n ℕ, Admissible p ∧ p.queries = M ∧
      (∀ T : ℝ, 0 ≤ T → (M : ℝ) * t ≤ T → TimeAtMost p T) ∧
      ∀ g : Super (Qubits n) (Qubits n), IsCP (evolution g t) → ∀ b : Bool,
        outputProbability p g b = ENNReal.ofReal (∑ f : Fin M → Bool,
          ((Matrix.of (fun (i j : Qubits n × (Mem × Slot)) => if i.1 = j.1 ∧ i.2.1 = j.2.1 then
                (if b then E f else 1 - E f) i.2.2 j.2.2 else 0)) *
            ((List.ofFn f).foldl
              (fun (st : List Bool × Op (Qubits n × (Mem × Slot))) (c : Bool) =>
                (st.1 ++ [c], applySuper (F st.1 c) (tensorId (evolution g t) st.2)))
              ([], init)).2).trace.re) := by sorry

end LindbladTolerant.Testing.PROT
