-- Prove2me | Theorems.hex_2a.hex_21.Thm_BoundedPrimeGap_zhangTheorem2_TypeIII
-- name    : BoundedPrimeGap.zhangTheorem2_TypeIII
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-14T13:42:38.703546+00:00
-- url     : https://prove2.me/theorems/2a21771a-0f26-53f0-9597-1820ec3fcfa1
-- title:
--   Zhang Theorem 2 (§13–§14): Type III estimate via Birch-Bombieri/Deligne
-- statement:
--   Zhang (2014), §13--§14, (13.1): for Type III $\gamma=\alpha*\kappa_{N_1}*\kappa_{N_2}*\kappa_{N_3}$, Birch--Bombieri (Lemma 12, from Deligne's Weil conjectures) combined with the $d=rq$ factorisation at small $r$ gives $\Delta(\gamma;d,c)\ll x^{1-\varepsilon/2}/d$, hence $\sum_{d,c}|\Delta(\gamma;d,c)|\ll xL^{-A}$. Stated uniformly for a finite list of Type III convolutions. Matches §13--§14, Lemma 12.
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

theorem zhangTheorem2_TypeIII {h : Fin 3500000 → ℕ} (hh : IsAdmissible h)
    (A : ℝ) :
    ∀ᶠ x : ℕ in atTop,
      ∀ γs : List (ℕ → ℝ),
        (∀ γ ∈ γs, IsTypeIII_Scale x γ) →
        (γs.map (fun γ => zhangDeltaSum x h γ)).sum ≤
          (x : ℝ) / 3 / (Real.log x) ^ A := by
  sorry
