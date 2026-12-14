-- Prove2me | Theorems.hex_1b.hex_26.Thm_BoundedPrimeGap_zhangTheorem2_BV_combination
-- name    : BoundedPrimeGap.zhangTheorem2_BV_combination
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-14T13:41:52.837013+00:00
-- url     : https://prove2.me/theorems/1b26ca49-9b55-5eec-9154-b2182a8d55b5
-- title:
--   Zhang Theorem 2 (§6): Bombieri-Vinogradov reduction and Type decomposition
-- statement:
--   Zhang (2014), §6: the range $d\le x^{1/2-\varepsilon}$ of (2.12) is handled by Bombieri--Vinogradov; for larger $d$ one imposes $(d,P_0)<D_1$, replaces $\theta$ by $\Lambda$, and applies Vaughan's identity (Lemma 6) to decompose the deviation into a finite family of Type I/II convolutions $\gamma_{12}$ and Type III convolutions $\gamma_3$. The node supplies those families and the inequality $E\le xL^{-A}/3+\sum\Delta(\gamma_{12})+\sum\Delta(\gamma_3)$. Matches §6 (6.1)--(6.7), Lemmas 6 and 8.
-- source:
--   Zhang, Bounded gaps between primes, Ann. of Math. 179 (2014)

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_58.hex_4b.Def_ZhangSieve
import Definitions.hex_63.hex_eb.Def_ZhangMainTerms
import Definitions.hex_db.hex_7b.Def_ZhangTheorem2Interface
open Filter
open Topology

namespace BoundedPrimeGap

theorem zhangTheorem2_BV_combination {h : Fin 3500000 → ℕ} (hh : IsAdmissible h)
    (A : ℝ) :
    ∀ᶠ x : ℕ in atTop,
      ∃ γ12s γ3s : List (ℕ → ℝ),
        (∀ γ ∈ γ12s, IsTypeI_II_Scale x γ) ∧
        (∀ γ ∈ γ3s, IsTypeIII_Scale x γ) ∧
        zhangError x h ≤ (x : ℝ) / 3 / (Real.log x) ^ A +
          (γ12s.map (fun γ => zhangDeltaSum x h γ)).sum +
          (γ3s.map (fun γ => zhangDeltaSum x h γ)).sum := by
  sorry
