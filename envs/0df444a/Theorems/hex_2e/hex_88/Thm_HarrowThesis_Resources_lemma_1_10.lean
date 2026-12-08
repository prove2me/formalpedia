-- Prove2me | Theorems.hex_2e.hex_88.Thm_HarrowThesis_Resources_lemma_1_10
-- name    : HarrowThesis.Resources.lemma_1_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:19:16.9681+00:00
-- url     : https://prove2.me/theorems/2e885756-8f9d-5a46-9681-0a9aa51a3b4e
-- title:
--   Lemma 1.10 (Sliding) (corrected: Alice–Bob product test states for depth ℓ ≥ 2) — m+ℓ−1 uses of a near-standard resource simulate m copies of a protocol
-- statement:
--   Let $(\mathcal N:\omega)^\ell=((\mathcal N_1:\omega_1),\dots,(\mathcal N_\ell:\omega_\ell))$ be a depth-$\ell$ finite resource whose test states, when $\ell\ge2$, are products $\omega_i=\omega_i^{A^{\rm rel}}\otimes\omega_i^{B^{\rm rel}}$ between Alice and Bob, and $\mathcal C$ a quantum operation with
--   $$\|(\mathcal C:\textstyle\bigotimes_i\omega_i)-\mathbf S[(\mathcal N:\omega)^\ell]\|\le\varepsilon.\qquad(1.7)$$
--   Then for any integer $m\ge1$ and any $\eta$-valid protocol $\mathbf P$ on $(\mathcal N:\omega)^\ell$ (with output $(\mathcal P:\Omega)$, $\Omega$ a state; $\varepsilon,\eta\ge0$) there is a $((m+\ell-1)(\varepsilon+2\sqrt\eta)+\eta)$-valid protocol $\mathbf P'$ on $(\mathcal C:\bigotimes_i\omega_i)^{\times(m+\ell-1)}$ such that
--   $$\|\mathbf P'[(\mathcal C:\textstyle\bigotimes_i\omega_i)^{\times(m+\ell-1)}]-(\mathbf P[(\mathcal N:\omega)^\ell])^{\otimes m}\|\le(m+\ell-1)(\varepsilon+2\sqrt\eta).$$
--
--   Differences from the source:
--   - correction: Lemma 1.10 for every depth-ℓ finite resource (N : ω)^ℓ → adds, for depth ℓ ≥ 2, the hypothesis that every test state ω_i is an Alice–Bob product state ω_i^{A^rel} ⊗ ω_i^{B^rel} (depth ℓ ≤ 1 keeps arbitrary test states); reason: false as printed for entangled test states: L = (A_{Φ₂}, (N : Φ₂)) with N consuming an ebit as its relative input, C = N₁ ⊗ N₂ (ε = 0), P = use the ebit of the first resource as input to the second (0-valid), m = 1, trivial Ω. Any P′ on (C : 1 ⊗ Φ₂)^{×2} must give the first use of C an input whose relative part is Φ₂, but before that use Alice and Bob hold only a product state, so no 0-valid P′ exists. The sliding protocol (Fig. 1-1) feeds the unused slots of the first and last ℓ − 1 layers locally prepared test states, which is possible exactly when they are product states; p. 29 notes that test states are almost always product states. For ℓ = 1 there are no unused slots (the m copies of P run one after another on their own inputs), so the hypothesis is imposed only for ℓ ≥ 2
--   - reading: any η-valid protocol P on (N : ω)^ℓ; integer m ≥ 1; ε, η → P built on any rearrangement L′ of the list L; 0 ≤ ε, 0 ≤ η; (P : Ω) with Ω a state; reason: P selects the order of use (step 1 of Definition 1.7); ε, η bound distances
--   - reading: η-validity ‖P̂_i(Ω) − ω_π(i)‖₁ ≤ η (Definition 1.7), with Ω the test state on A^rel B^rel only → the bound holds for every input state of A′B′ whose restriction to A^rel B^rel is Ω; reason: P_i also acts on the absolute inputs, so P̂_i(Ω) is determined only after fixing an extension of Ω; the book quantifies over extensions in (1.6) and Definition 1.12
--   - encoding: depth-ℓ resource = unordered collection; a protocol selects a permutation π (Definition 1.7); sequences (α_n)_{n≥1}; floors ⌊·⌋ → a list of finite resources; a protocol is built for the list order and Achieves allows any rearrangement L′ ~ L; sequences indexed from n = 0 (α_0 is data, referred to by (1.10) at n = 1 and by zα for zn < 1); Nat.floor and natural-number division; reason: choosing π is choosing the order of use, so the class of protocols is the same; same instances
--   - encoding: finite quantum systems A, B, … with density operators and quantum operations (QQ formalism, all spaces finite, p. 21) → finite types; states = PSD trace-one matrices; joint system AB = product type; operations = completely positive trace-preserving MatrixMap (Schrödinger picture); reason: every finite-dimensional Hilbert space with a basis is ℂ^X for a finite set X; same instances
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Lemma 1.10, p. 32

import Mathlib
import Definitions.hex_7e.hex_50.Def_HarrowThesis_Resources_Protocol

open scoped Matrix ComplexOrder MatrixMap Kronecker

namespace HarrowThesis.Resources

/-- **Lemma 1.10 (Sliding)**, Harrow, *Applications of coherent classical communication and the Schur transform to quantum
information theory*, arXiv:quant-ph/0512255v1, p. 32 (corrected: for depth `ℓ ≥ 2`, test
states that are products between Alice and Bob). Let `(N : ω)^ℓ = ((N₁ : ω₁), …, (N_ℓ : ω_ℓ))` (the
list `L`) be a depth-ℓ finite resource whose test states, when `ℓ ≥ 2`, are Alice–Bob product states, and `C` a quantum operation
with `‖(C : ⊗_i ω_i) − S[(N : ω)^ℓ]‖ ≤ ε` (1.7). Then for any integer `m ≥ 1` and any `η`-valid
protocol `P` on `(N : ω)^ℓ` (using the entries in the order of a rearrangement `L′`, with output
`(P : Ω)`), there is a `((m + ℓ − 1)(ε + 2√η) + η)`-valid protocol `P′` on
`(C : ⊗_i ω_i)^{×(m+ℓ−1)}` with `‖P′[(C : ⊗_i ω_i)^{×(m+ℓ−1)}] − (P[(N : ω)^ℓ])^{⊗m}‖ ≤
(m + ℓ − 1)(ε + 2√η)`. -/
theorem lemma_1_10 (L : List FinRes) (hL : ∀ r ∈ L, r.IsValid)
    (hprod : 2 ≤ L.length → ∀ r ∈ L, r.slot.HasProductTest)
    (C : MatrixMap (standardProtocol L).slot.In (standardProtocol L).slot.Out ℂ)
    (hC : IsOperation C) (ε η : ℝ) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (h17 : (standardProtocol L).slot.dist C (standardProtocol L).op ≤ ENNReal.ofReal ε)
    (m : ℕ) (hm : 1 ≤ m) (L' : List FinRes) (hL' : L'.Perm L) (t : Slot) (hΩ : IsDensity t.ω)
    (P : Protocol (L'.map FinRes.slot) t) (hP : P.IsValid η (OpList.ofRes L')) :
    Achieves (List.replicate (m + L.length - 1) ⟨(standardProtocol L).slot, C⟩)
      (FinRes.tensorPow ⟨t, P.eval (OpList.ofRes L')⟩ m)
      (((m + L.length - 1 : ℕ) : ℝ) * (ε + 2 * Real.sqrt η) + η)
      (((m + L.length - 1 : ℕ) : ℝ) * (ε + 2 * Real.sqrt η)) := by sorry

end HarrowThesis.Resources
