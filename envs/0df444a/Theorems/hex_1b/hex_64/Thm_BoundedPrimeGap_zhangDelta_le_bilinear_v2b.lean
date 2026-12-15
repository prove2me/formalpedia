-- Prove2me | Theorems.hex_1b.hex_64.Thm_BoundedPrimeGap_zhangDelta_le_bilinear_v2b
-- name    : BoundedPrimeGap.zhangDelta_le_bilinear_v2b
-- status  : Proved
-- author  : @amenyxia
-- created : 2026-12-15T14:35:39.814006+00:00
-- url     : https://prove2.me/theorems/1b64531c-cdf0-5c6b-af30-803609db1f47
-- title:
--   L01 v2b (REPAIRED): bilinear majorization with 1/phi(d) kernel
-- statement:
--   L01 v2b (REPAIRED): bilinear majorization with 1/phi(d) kernel
-- source:
--   orchestrator inline-publish

import Mathlib

-- inlined local definitions (platform Def modules are empty shells)
/-- I(F) = ∫ F^2 over R^k. -/
noncomputable def integralI {k : ℕ} (F : (Fin k → ℝ) → ℝ) : ℝ :=
  ∫ t : Fin k → ℝ, (F t) ^ 2

/-- The dilated simplex c·R_k. -/
def simplex (c : ℝ) (k : ℕ) : Set (Fin k → ℝ) :=
  {t | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ c}

/-- Paper (2.13): x_1 = x^{3/8+8ϖ}, with ϖ = 1/1168. -/
noncomputable def zhangX1 (x : ℕ) : ℝ :=
  (x : ℝ) ^ ((3 : ℝ) / 8 + 8 * ((1 : ℝ) / 1168))

/-- The discrepancy of von Mangoldt's function on [x,2x) in the residue class a mod q. -/
noncomputable def Δ (x q a : ℕ) : ℝ :=
  (∑ n ∈ Finset.Ico x (2*x), if n % q = a % q then ArithmeticFunction.vonMangoldt n else 0)
    - (1 / (Nat.totient q : ℝ)) *
      (∑ n ∈ Finset.Ico x (2*x), if n.Coprime q then ArithmeticFunction.vonMangoldt n else 0)

/-- J_{i,1-ε}(F): integrate F in coordinate i, square, integrate over
    the (1-ε)-dilated simplex in the remaining coordinates. -/
noncomputable def integralJ {k : ℕ} (ε : ℝ) (i : Fin k) (F : (Fin k → ℝ) → ℝ) : ℝ :=
  ∫ t : Fin k → ℝ,
    if (∀ j : Fin k, j ≠ i → 0 ≤ t j) ∧ (∑ j ∈ Finset.univ.erase i, t j) ≤ 1 - ε then
      (∫ s : ℝ, F (Function.update t i s)) ^ 2 else 0

/-- Zhang (2.4): Δ(γ; d, c) = Σ_{n∼x, n≡c (d)} γ(n) − (1/φ(d)) Σ_{n∼x,(n,d)=1} γ(n). -/
noncomputable def zhangDelta (x d c : ℕ) (γ : ℕ → ℝ) : ℝ :=
  (∑ n ∈ Finset.Ico x (2 * x), if n % d = c % d then γ n else 0) -
    (1 / (Nat.totient d : ℝ)) *
      (∑ n ∈ Finset.Ico x (2 * x), if n.Coprime d then γ n else 0)

/-- M_{k,ε}: the supremum of Σ_i J_{i,1-ε}(F) / I(F) over nonzero
    square-integrable F supported on (1+ε)·R_k. -/
noncomputable def M (k : ℕ) (ε : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ F : (Fin k → ℝ) → ℝ,
    (∀ t, t ∉ simplex (1 + ε) k → F t = 0) ∧ integralI F ≠ 0 ∧
    r = (∑ i : Fin k, integralJ ε i F) / integralI F}


set_option maxHeartbeats 2000000

open Filter
open Topology

namespace BoundedPrimeGap

/-- An element of `Finset.Ico x (2*x)` is nonzero. -/
private theorem ne_zero_of_mem_Ico_mul {x t : ℕ}
    (ht : t ∈ Finset.Ico x (2 * x)) : t ≠ 0 := by
  have h1 := (Finset.mem_Ico.mp ht).1
  have h2 := (Finset.mem_Ico.mp ht).2
  intro hz
  rw [hz] at h1 h2
  omega

/-- Reindexing of a divisor convolution into a bilinear sum: the map
`(t, e) ↦ (e, t/e)` is a bijection between
`{ (t,e) : t ∈ Ico x (2x), e ∣ t, e ∈ S, t/e ∈ T }` and
`{ (m,n) : m ∈ S, n ∈ T, m*n ∈ Ico x (2x) }`
(valid since every `e ∈ S` is nonzero). -/
private theorem bilinear_reindex {x : ℕ} {S T : Finset ℕ} {G K : ℕ → ℝ}
    (hS : ∀ e ∈ S, e ≠ 0) :
    (∑ t ∈ Finset.Ico x (2 * x), ∑ e ∈ Nat.divisors t,
        (if e ∈ S ∧ t / e ∈ T then G e else 0) * K t)
      = ∑ m ∈ S, ∑ n ∈ T,
        (if m * n ∈ Finset.Ico x (2 * x) then G m * K (m * n) else 0) := by
  -- LHS as a filtered sigma-sum.
  have hL : (∑ t ∈ Finset.Ico x (2 * x), ∑ e ∈ Nat.divisors t,
        (if e ∈ S ∧ t / e ∈ T then G e else 0) * K t)
      = ∑ p ∈ ((Finset.Ico x (2 * x)).sigma Nat.divisors).filter
          (fun p => p.2 ∈ S ∧ p.1 / p.2 ∈ T), G p.2 * K p.1 := by
    rw [Finset.sum_sigma']
    have hsplit : (∑ p ∈ (Finset.Ico x (2 * x)).sigma Nat.divisors,
        (if p.2 ∈ S ∧ p.1 / p.2 ∈ T then G p.2 else 0) * K p.1)
      = ∑ p ∈ (Finset.Ico x (2 * x)).sigma Nat.divisors,
        (if p.2 ∈ S ∧ p.1 / p.2 ∈ T then G p.2 * K p.1 else 0) :=
      Finset.sum_congr rfl fun p _ => by
        by_cases h : p.2 ∈ S ∧ p.1 / p.2 ∈ T <;> simp [h]
    rw [hsplit, ← Finset.sum_filter]
  -- RHS as a filtered sigma-sum.
  have hR : (∑ m ∈ S, ∑ n ∈ T,
        (if m * n ∈ Finset.Ico x (2 * x) then G m * K (m * n) else 0))
      = ∑ p ∈ (S.sigma (fun _ => T)).filter (fun p => p.1 * p.2 ∈ Finset.Ico x (2 * x)),
        G p.1 * K (p.1 * p.2) := by
    rw [Finset.sum_sigma', ← Finset.sum_filter]
  rw [hL, hR]
  -- Bijection (t, e) ↦ (e, t/e) between the two filtered sigma-fins.
  refine Finset.sum_bij (fun (p : Σ _ : ℕ, ℕ) _ => ⟨p.2, p.1 / p.2⟩) ?hi ?inj ?surj ?hval
  · -- maps into the target
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_sigma] at hp ⊢
    have hpdvd : p.2 ∈ Nat.divisors p.1 := hp.1.2
    refine ⟨⟨hp.2.1, hp.2.2⟩, ?_⟩
    have heq : p.2 * (p.1 / p.2) = p.1 :=
      Nat.mul_div_cancel' (Nat.mem_divisors.mp hpdvd).1
    rw [heq]
    exact hp.1.1
  · -- injective
    intro p₁ hp₁ p₂ hp₂ h
    have h1 : p₁.2 = p₂.2 := congrArg Sigma.fst h
    have h2 : p₁.1 / p₁.2 = p₂.1 / p₂.2 := congrArg Sigma.snd h
    have hdvd₁ : p₁.2 ∣ p₁.1 :=
      (Nat.mem_divisors.mp ((Finset.mem_sigma.mp (Finset.mem_filter.mp hp₁).1).2)).1
    have hdvd₂ : p₂.2 ∣ p₂.1 :=
      (Nat.mem_divisors.mp ((Finset.mem_sigma.mp (Finset.mem_filter.mp hp₂).1).2)).1
    have e1 : p₁.1 = p₁.2 * (p₁.1 / p₁.2) := (Nat.mul_div_cancel' hdvd₁).symm
    have e2 : p₂.1 = p₂.2 * (p₂.1 / p₂.2) := (Nat.mul_div_cancel' hdvd₂).symm
    have hfst : p₁.1 = p₂.1 := by rw [e1, h2, h1]; exact e2.symm
    have eta₁ : p₁ = ⟨p₁.1, p₁.2⟩ := (Sigma.eta p₁).symm
    have eta₂ : p₂ = ⟨p₂.1, p₂.2⟩ := (Sigma.eta p₂).symm
    rw [eta₁, eta₂, hfst, h1]
  · -- surjective
    intro q hq
    have hq' := Finset.mem_filter.mp hq
    have hqS : q.1 ∈ S ∧ q.2 ∈ T := Finset.mem_sigma.mp hq'.1
    have hqIco : q.1 * q.2 ∈ Finset.Ico x (2 * x) := hq'.2
    have hq1 : q.1 ≠ 0 := hS q.1 hqS.1
    have hdiv : q.1 * q.2 / q.1 = q.2 :=
      Nat.mul_div_cancel_left q.2 (Nat.pos_of_ne_zero hq1)
    refine ⟨⟨q.1 * q.2, q.1⟩, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨hqIco, ?_⟩, ⟨hqS.1, ?_⟩⟩
      · exact Nat.mem_divisors.mpr ⟨Nat.dvd_mul_right q.1 q.2,
          ne_zero_of_mem_Ico_mul hqIco⟩
      · show q.1 * q.2 / q.1 ∈ T
        rw [hdiv]
        exact hqS.2
    · show (⟨q.1, q.1 * q.2 / q.1⟩ : Σ _ : ℕ, ℕ) = q
      rw [hdiv]
  · -- values match
    intro p hp
    have hpdvd : p.2 ∈ Nat.divisors p.1 := (Finset.mem_sigma.mp (Finset.mem_filter.mp hp).1).2
    show G p.2 * K p.1 = G p.2 * K (p.2 * (p.1 / p.2))
    rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hpdvd).1]

/-- L01 — Bilinear expansion of the γ-deformed discrepancy.
Expanding γ via its v2 scale decomposition (γ t = Σ_{m|t, m∈Ico N₁ (2N₁), t/m ∈
Ico (M·N₂·N₃) (2·M·N₂·N₃)} α m, |α| ≤ 1) turns
`zhangDelta x d c γ = Σ_{t∈Ico x (2x)} γ t · K(t)`,
`K(t) = [t≡c mod d] − (1/φ(d))·[Coprime t d]`
into a bilinear sum over (m,n)-pairs with kernel evaluated at m·n; the triangle
inequality gives the stated bound. Pure combinatorics — no analysis. -/

theorem zhangDelta_le_bilinear_v2b
    (x d c : ℕ) (γ : ℕ → ℝ)
    (M N₁ N₂ N₃ : ℕ) (α : ℕ → ℝ)
    (hM : 1 ≤ M) (hN₃ : 1 ≤ N₃) (hN₃₂ : N₃ ≤ N₂) (hN₂₁ : N₂ ≤ N₁)
    (hX1 : (M:ℝ)*(N₁:ℝ) ≤ zhangX1 x)
    (hX : (M:ℝ)*(N₁:ℝ)*(N₂:ℝ)*(N₃:ℝ) ≤ 8*(x:ℝ))
    (hγform : ∀ n, γ n = ∑ e ∈ Nat.divisors n,
      if e ∈ Finset.Ico N₁ (2*N₁) ∧ n/e ∈ Finset.Ico (M*N₂*N₃) (2*(M*N₂*N₃))
      then α e else 0)
    (hα : ∀ n, |α n| ≤ 1)
    (hγbd : ∀ n, γ n ≠ 0 → n ≤ 8*x) :
    |zhangDelta x d c γ| ≤
      ∑ m ∈ Finset.Ico N₁ (2*N₁),
        ∑ n ∈ Finset.Ico (M*N₂*N₃) (2*(M*N₂*N₃)),
          |α m| *
            |(if m*n ∈ Finset.Ico x (2*x) ∧ m*n % d = c % d then (1:ℝ) else 0) -
             (if m*n ∈ Finset.Ico x (2*x) ∧ Nat.Coprime (m*n) d
              then (1 / (Nat.totient d : ℝ)) else 0)| := by sorry
