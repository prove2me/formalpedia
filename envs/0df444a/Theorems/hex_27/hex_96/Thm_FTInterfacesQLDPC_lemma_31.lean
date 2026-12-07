-- Prove2me | Theorems.hex_27.hex_96.Thm_FTInterfacesQLDPC_lemma_31
-- name    : FTInterfacesQLDPC.lemma_31
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:43.416343+00:00
-- url     : https://prove2.me/theorems/27969294-e381-51fe-a14e-17ed56bf4cac
-- title:
--   Lemma 31 — the interface $\Xi^{[h]}_{r,r'}$ with locally stochastic block failures
-- statement:
--   Assume the standing assumptions of Section 4. There are a polynomial $p$, constants $\mu,\theta,\theta'>0$ and a threshold $\delta_{\rm th}>0$ such that for every $0<\delta<\delta_{\rm th}$ and $h\ge1$ there is a non-increasing function $\bar r(\bar\delta)>0$ of the target error rate $\bar\delta>0$ with the following property. For $r>r'\ge\bar r(\bar\delta)$, every reference $R$ and every channel $\mathcal N$ on $h$ blocks of $C_r$ and $R$ with $|\mathcal N|_{\rm red}\le\mu n_r$ on each block, there is a circuit $\Xi^{[h]}_{r,r'}$ with $n_rh$-qubit input and $2^{r-r'}n_{r'}h$-qubit output (blocks $(i,j)$, $i\in[h]$, $j\in[2^{r-r'}]$), working on fewer than $\theta p(m_r)m_r+\theta'm_rh$ qubits, such that for every choice of the fault channels
--   $$(\tilde{\mathcal T}_{\Xi^{[h]}_{r,r'}}\otimes\mathcal I[R])\circ\mathcal N\circ\Big(\big(\textstyle\bigotimes_i\mathcal E^i_r\big)\otimes\mathcal I[R]\Big)=\sum_{F}\sum_{\omega\in\Omega_F}\Pr(F,\omega)\,\mathcal T_{F,\omega}\qquad(73),$$
--   $$\mathcal T_{F,\omega}=\Big(\big(\textstyle\bigotimes_{(i,j)\notin F}\mathcal I^{i,j}_{n_{r'}}\big)\otimes\mathcal Z_{F,\omega}\otimes\mathcal I[R]\Big)\circ\mathcal N_{F,\omega}\circ\Big(\big(\textstyle\bigotimes_{(i,j)\notin F}\mathcal E^{i,j}_{r'}\big)\otimes\mathcal E_{F,\omega}\otimes\mathcal I[R]\Big)\qquad(74),$$
--   where $\Omega_F$ is finite, $\Pr$ is a probability distribution, $\mathcal E_{F,\omega}=\bigotimes_{r''=r'}^{r}\mathcal E_{r''}^{\otimes g_{r''}}$ is the encoding of the $|F|m_{r'}$ logical qubits of the blocks in $F$, regrouped into $g_{r''}$ blocks of $m_{r''}$ qubits with $\sum_{r''}g_{r''}2^{r''-r'}=|F|$ (footnote 11), $\mathcal Z_{F,\omega}$ a channel from its output to $|F|n_{r'}$ qubits, $\mathcal N_{F,\omega}$ a channel with reduced weight at most $\mu n_{r'}$ on each block $(i,j)\notin F$, and for every set $T$ of blocks
--   $$\Pr(T\subseteq F)\le\bar\delta^{|T|}\qquad(75).$$
--
--   This interface reduces the encoding level with constant qubit overhead while keeping the block failures local stochastic.
--
--   Differences from the source:
--   - reading: N on n_r h qubits fixed before δ̄, r̄ and r; ∃ Ξ after N → r̄ chosen after δ and h; N quantified after r, r' and before ∃ Ξ; reason: N acts on blocks of C_r, so it can only be chosen once r is; r̄ comes from Lemma 34 and depends on δ, δ̄
--   - encoding: T̃_Ξ ∘ N ∘ ((⊗E^i_r) ⊗ I[R]) in eq. (73) → (T̃_Ξ ⊗ I[R]) ∘ N ∘ ((⊗E^i_r) ⊗ I[R]); reason: the reference is untouched by the circuit, as in every other equation
--   - reading: E_{F,ω} a channel from |F|m_{r'} qubits to a larger system; footnote 11: E_{F,ω} = ⊗_{r''=r'}^{r} E_{r''}^{⊗g_{r''}} after regrouping the blocks of F, Σ g_{r''} 2^{r''−r'} = |F| → the footnote's form: numbers g_{r''}, a regrouping bijection of the |F| m_{r'} logical qubits onto g_{r''} blocks of m_{r''} qubits, and E_{F,ω} the product of the encodings E_{r''} with gauge states; reason: footnote 11 states the precise form ('More precisely'); the regrouping and the gauge states are not specified, so they are existential
--   - reading: Ω_F a finite set depending on F, Pr(F, ω) → Ω_F = Fin k_F, Pr ≥ 0 summing to 1; reason: Pr is a probability distribution on the pairs (F, ω)
--   - reading: target error rate δ̄ → δ̄ > 0; reason: a rate; for δ̄ ≥ 1 the bound is trivial
--   - reading: E_r^{⊗h} with the gauge state η suppressed (eq. (49), arbitrary η) → a gauge state η_i for every block, the statement holds for all of them (quantified after the circuit wherever the statement has one); reason: eq. (49) leaves η arbitrary and the paper drops it from the notation; the proofs compose blocks encoded with different gauge states
--   - reading: output encodings E_{r'} with suppressed gauge state → some gauge states η' of the output blocks (existential, part of the right-hand side); reason: the right-hand side is produced by the interface, which prepares fresh gauge qubits of C_{r'} (p. 26); their state is not specified
--   - reading: the noisy realization under circuit-level stochastic noise (Def. 11) → the identity holds for every admissible choice of the arbitrary fault channels Z at every location; the right-hand side may depend on that choice; reason: Def. 11: Z is an arbitrary channel and can be different in each location
--   - reading: a finite gate set A with idle, computational-basis initialization and measurement, a universal unitary set (e.g. CNOT, H, T) and classically controlled versions → A = {idle (quantum or classical wire), |0⟩-preparation, Z-measurement, CNOT, H, T, classically controlled CNOT, H, T}; classical processing is built from these gates and is noisy like every location; reason: the paper names CNOT, H, T as its example and does not specify a noiseless classical co-processor (Defs. 10-11 make every location noisy)
--   - generalization: an efficient (polynomial-time) classical decoder → decoders computed by Boolean circuits over {AND, XOR, NOT, 1} of size at most A n_r^k + A; reason: a polynomial-time decoder has polynomial-size circuits, so the Lean hypothesis is implied by the paper's and the statement covers more; the construction only needs the decoding as a poly-size circuit
--   - reading: the decoder outputs a valid correction (residual equivalent to the identity) → the residual error commutes with the checks and acts trivially on the protected logical qubits (a stabilizer times a gauge operator); reason: Section 3.1 uses the subsystem code C_r with distance (46), so only the protected logical qubits must be restored
--   - reading: d_min^{(r)}, the minimum distance of the subsystem code → every Pauli commuting with the checks and acting non-trivially on the protected logical qubits has weight ≥ β n_r (dressed distance); reason: the paper does not define the subsystem distance beyond eq. (9); this is the standard notion and equals eq. (9) without gauge qubits
--   - encoding: m_r logical qubits teleported into 2^{r-r'} blocks of m_{r'} (B'_i consecutive, p. 25) → the binder hm : m_r = 2^{r-r'} m_{r'} and the consecutive split Fin m_r ≃ Fin 2^{r-r'} × Fin m_{r'}; reason: the equality follows from eq. (45); it is needed to name the split of the logical qubits
--   - encoding: a circuit with n-qubit input and m-qubit output → an IOCircuit: a circuit whose input and output wires are all quantum, with a labelling of them by the named qubit registers; reason: identifying the circuit's wires with the qubits of the blocks is part of specifying the circuit
--   - encoding: noise parameter δ < δ_th → 0 < δ < δ_th; reason: Def. 11 takes δ > 0
--   - encoding: a reference system R → any finite-dimensional R (a finite type indexing a basis); reason: all systems in the paper are finite-dimensional
-- source:
--   arXiv:2602.16948v2, Lemma 31, p. 33

import Mathlib
import Definitions.hex_27.hex_50.Def_FTInterfacesQLDPC_Setting
set_option synthInstance.maxSize 1024

namespace FTInterfacesQLDPC

/-- Lemma 31 (arXiv:2602.16948v2, p. 33), the interface `Ξ^{[h]}_{r,r'}`. Under the standing
assumptions of Section 4 there are a polynomial `p`, constants `μ, θ, θ' > 0` and a threshold
`δ_th > 0` such that for every `δ < δ_th` and `h ≥ 1` there is a non-increasing function
`r̄ (δ̄) > 0` of the target error rate `δ̄ > 0` with the following property. For `r > r' ≥ r̄(δ̄)`,
every reference `R` and channel `N` on `h` blocks of `C_r` with `|N|_red ≤ μ n_r` on
each block, there is a circuit `Ξ^{[h]}_{r,r'}` with `n_r h`-qubit input and `2^{r-r'} n_{r'} h`-qubit
output (blocks `(i, j)`, `i ∈ [h]`, `j ∈ [2^{r-r'}]`), on fewer than `θ p(m_r) m_r + θ' m_r h`
qubits, such that for all gauge states of the input blocks and every choice of the fault channels
`(T̃_Ξ ⊗ I[R]) ∘ N ∘ ((⊗_i E^i_r) ⊗ I[R]) = Σ_F Σ_{ω ∈ Ω_F} Pr(F, ω) T_{F,ω}` (eq. (73)) with
`T_{F,ω} = ((⊗_{(i,j) ∉ F} I^{i,j}) ⊗ Z_{F,ω} ⊗ I[R]) ∘ N_{F,ω} ∘ ((⊗_{(i,j) ∉ F} E^{i,j}_{r'}) ⊗
E_{F,ω} ⊗ I[R])` (eq. (74)): `Ω_F` finite, `Pr` a probability distribution, `E_{F,ω}` the encoding
`⊗_{r''=r'}^{r} E_{r''}^{⊗ g_{r''}}` of the `|F| m_{r'}` logical qubits of the blocks in `F`,
regrouped into `g_{r''}` blocks of `m_{r''}` qubits with `Σ_{r''} g_{r''} 2^{r''-r'} = |F|`
(footnote 11), `Z_{F,ω}` a channel from its output to `|F| n_{r'}` qubits, `N_{F,ω}` a channel of reduced weight at most `μ n_{r'}`
on each block `(i, j) ∉ F`, and `Pr(T ⊆ F) ≤ δ̄^{|T|}` for every set `T` of blocks (eq. (75)). -/
theorem lemma_31 (S : Setting) (hS : S.Holds) :
    ∃ (p : Polynomial ℝ) (μ δth θ θ' : ℝ), 0 < μ ∧ 0 < δth ∧ 0 < θ ∧ 0 < θ' ∧
      ∀ δ : ℝ, 0 < δ → δ < δth → ∀ h : ℕ, 1 ≤ h →
      ∃ rbar : ℝ → ℕ, (∀ δbar, 0 < δbar → 0 < rbar δbar) ∧ AntitoneOn rbar (Set.Ioi 0) ∧
      ∀ δbar : ℝ, 0 < δbar → ∀ r r' : ℕ, rbar δbar ≤ r' → r' < r →
      ∀ (hm : S.fam.m r = 2 ^ (r - r') * S.fam.m r'),
      ∀ (R : Type) [Fintype R] [DecidableEq R]
        (N : Chan (Qb (Fin h × Fin (S.fam.n r)) × R) (Qb (Fin h × Fin (S.fam.n r)) × R)),
        IsChannel N → UnifRedWeightLE (S.fam.code r) (μ * S.fam.n r) N →
      ∃ Ξ : IOCircuit (Fin h × Fin (S.fam.n r)) ((Fin h × Fin (2 ^ (r - r'))) × Fin (S.fam.n r')),
        (Ξ.circ.qubitCount : ℝ) <
          θ * p.eval (S.fam.m r : ℝ) * S.fam.m r + θ' * S.fam.m r * h ∧
        ∀ η : GaugeStates (S.fam.code r) (Fin h), η.Valid →
        ∀ Z : Ξ.circ.Faults, Ξ.circ.ValidFaults Z →
        ∃ (k : Finset (Fin h × Fin (2 ^ (r - r'))) → ℕ)
          (Pr : (F : Finset (Fin h × Fin (2 ^ (r - r')))) → Fin (k F) → ℝ)
          (g : (F : Finset (Fin h × Fin (2 ^ (r - r')))) → Fin (k F) → Fin (r - r' + 1) → ℕ)
          (reg : (F : Finset (Fin h × Fin (2 ^ (r - r')))) → (ω : Fin (k F)) →
            {b // b ∈ F} × Fin (S.fam.m r') ≃
              Σ c : (Σ l : Fin (r - r' + 1), Fin (g F ω l)), Fin (S.fam.m (r' + c.1)))
          (ηL : (F : Finset (Fin h × Fin (2 ^ (r - r')))) → (ω : Fin (k F)) →
            (c : Σ l : Fin (r - r' + 1), Fin (g F ω l)) →
              Matrix (Qb (Fin (S.fam.code (r' + c.1)).g)) (Qb (Fin (S.fam.code (r' + c.1)).g)) ℂ)
          (NF : (F : Finset (Fin h × Fin (2 ^ (r - r')))) → (ω : Fin (k F)) →
            Chan (Qb ({b // ¬ b ∈ F} × Fin (S.fam.n r')) ×
                (Qb (Σ c : (Σ l : Fin (r - r' + 1), Fin (g F ω l)), Fin (S.fam.n (r' + c.1))) × R))
              (Qb ({b // ¬ b ∈ F} × Fin (S.fam.n r')) ×
                (Qb (Σ c : (Σ l : Fin (r - r' + 1), Fin (g F ω l)), Fin (S.fam.n (r' + c.1))) × R)))
          (ZF : (F : Finset (Fin h × Fin (2 ^ (r - r')))) → (ω : Fin (k F)) →
            Chan (Qb (Σ c : (Σ l : Fin (r - r' + 1), Fin (g F ω l)), Fin (S.fam.n (r' + c.1))))
              (Qb ({b // b ∈ F} × Fin (S.fam.n r'))))
          (η' : (F : Finset (Fin h × Fin (2 ^ (r - r')))) → Fin (k F) →
            GaugeStates (S.fam.code r') {b // ¬ b ∈ F}),
          (∀ F ω, 0 ≤ Pr F ω) ∧ ∑ F, ∑ ω, Pr F ω = 1 ∧
          (∀ T : Finset (Fin h × Fin (2 ^ (r - r'))),
            ∑ F ∈ Finset.univ.filter (fun F => T ⊆ F), ∑ ω, Pr F ω ≤ δbar ^ T.card) ∧
          (∀ F ω, ∑ l, g F ω l * 2 ^ (l : ℕ) = F.card ∧ (∀ c, IsDensity (ηL F ω c)) ∧
            IsChannel (NF F ω) ∧
            UnifRedWeightLE (S.fam.code r') (μ * S.fam.n r') (NF F ω) ∧ IsChannel (ZF F ω) ∧
            (η' F ω).Valid) ∧
          withRef R (Ξ.io.noisy δ Z) ∘ N ∘ withRef R (encBlocks (S.fam.code r) η) =
            fun ρ => ∑ F, ∑ ω, ((Pr F ω : ℝ) : ℂ) •
              (relabel R (splitBlocks (I := Fin (S.fam.n r')) (· ∈ F)).symm ∘
                reindexChan (sumRefEquivR _ _ R).symm ∘
                tensorChan id (withRef R (ZF F ω)) ∘ NF F ω ∘
                tensorChan (encBlocks (S.fam.code r') (η' F ω))
                  (withRef R (levelEnc S.fam (fun c : (Σ l : Fin (r - r' + 1), Fin (g F ω l)) => r' + (c.1 : ℕ)) (ηL F ω) ∘
                    reindexChan (Equiv.arrowCongr (reg F ω) (Equiv.refl (ZMod 2)))))  ∘
                reindexChan (sumRefEquivR _ _ R) ∘
                relabel R (splitBlocks (I := Fin (S.fam.m r')) (· ∈ F)) ∘
                relabel R (refineBlocks (levelSplit S.fam r r' hm))) ρ := by sorry

end FTInterfacesQLDPC
