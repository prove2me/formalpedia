-- Prove2me | Theorems.hex_1c.hex_67.Thm_CityPRS_prs_owsg
-- name    : CityPRS.prs_owsg
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T20:20:52.746127+00:00
-- url     : https://prove2.me/theorems/1c67b8bf-aa83-5581-b65c-eb8734528fc3
-- title:
--   Pseudorandom states imply one-way state generators
-- statement:
--   Let $G$ be a state generator with keys $K$ and pure states $\varphi_k$ on $\mathbb{C}^d$, $d\ge1$. For every $t$-copy inverter $M=(M_{k'})_{k'\in K}$ (a POVM on $(\mathbb{C}^d)^{\otimes t}$), the fixed reduction
--   $$\mathrm{invTest}(M)=\sum_{k'}M_{k'}\otimes|\varphi_{k'}\rangle\langle\varphi_{k'}|$$
--   (run the inverter, then test one fresh copy against its output) is an effect on $t+1$ copies, and
--   $$\mathrm{Adv}^{\mathrm{owsg}}_{G,t}(M)\;\le\;\mathrm{Adv}^{\mathrm{prs}}_{G,t+1}(\mathrm{invTest}(M))+\frac{|K|}{d},$$
--   where $\mathrm{Adv}^{\mathrm{owsg}}_{G,t}(M)=\mathbb{E}_k\sum_{k'}\langle\varphi_k^{\otimes t}|M_{k'}|\varphi_k^{\otimes t}\rangle|\langle\varphi_{k'}|\varphi_k\rangle|^2$ and $\mathrm{Adv}^{\mathrm{prs}}_{G,t}(E)=|\mathbb{E}_k\langle\varphi_k^{\otimes t}|E|\varphi_k^{\otimes t}\rangle-\operatorname{tr}(E\,\mathrm{haar}_t)|$. So a PRS with $|K|/d$ negligible is a OWSG.
-- source:
--   Morimae–Yamakawa, Quantum Commitments and Signatures without One-Way Functions, CRYPTO 2022, https://arxiv.org/abs/2112.06369 (PRS ⇒ OWSG)

import Mathlib
import Definitions.hex_4a.hex_14.Def_CityPRS

namespace CityPRS

open scoped BigOperators Matrix ComplexOrder

/-- **PRS ⇒ OWSG** (Morimae–Yamakawa, CRYPTO 2022; see also Ji–Liu–Song, CRYPTO 2018). For a
valid state generator `G` with output dimension `d` and every `t`-copy inverter `M` (a POVM),
the fixed reduction `invTest G M` is an effect on `t + 1` copies and
`owsgAdv G t M ≤ prsAdv G (t+1) (invTest G M) + |K| / d`. -/
theorem prs_owsg {K : Type} [Fintype K] {d t : ℕ} (hd : 0 < d) (G : StateGen K d)
    (hG : G.IsValid) (M : K → Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ) (hM : IsPOVM M) :
    IsEffect (invTest G M) ∧
      owsgAdv G t M ≤ prsAdv G (t + 1) (invTest G M) + (Fintype.card K : ℝ) / d := by
  sorry

end CityPRS
