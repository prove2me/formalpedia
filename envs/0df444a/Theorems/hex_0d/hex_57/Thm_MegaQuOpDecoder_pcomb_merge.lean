-- Prove2me | Theorems.hex_0d.hex_57.Thm_MegaQuOpDecoder_pcomb_merge
-- name    : MegaQuOpDecoder.pcomb_merge
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:06.400469+00:00
-- url     : https://prove2.me/theorems/0d5743aa-b2b7-5993-abb0-3204b84d8c19
-- title:
--   Combined prior $p_{\mathrm{comb}}$ — two independent mechanisms with identical columns merge into one variable with prior $p_1(1-p_2)+p_2(1-p_1)$
-- statement:
--   (a) Let $A,B$ be independent events of a probability space with probabilities $p_1=\Pr(A)$ and $p_2=\Pr(B)$. Then the probability that exactly one of them occurs is
--   $$\Pr\big((A\setminus B)\cup(B\setminus A)\big)=p_1(1-p_2)+p_2(1-p_1)=p_{\mathrm{comb}}(p_1,p_2).$$
--
--   (b) Let $(H,p)$ be a detector error model with priors in $[0,1]$, and let $j\ne k$ be two mechanisms with identical detector columns ($H_{dj}=H_{dk}$ for every detector $d$). Delete column $k$ and give $j$ the prior $p_{\mathrm{comb}}(p_j,p_k)$ (all other priors unchanged). The resulting DEM on the mechanisms $E\setminus\{k\}$ has the same syndrome law as $(H,p)$: the two mechanisms are represented by a single error variable with the combined prior.
--
--   Differences from the source:
--   - encoding: "two independent error mechanisms … with probabilities p1 and p2", "exactly one of them occurs" → (a) two measurable events independent under a probability measure, exactly one = $(A\setminus B)\cup(B\setminus A)$, probabilities `μ.real`; reason: Lean convention for events, the same statement for every pair of independent events.
--   - reading: "can be represented by a single error variable with a modified prior" → (b) deleting column $k$ and giving $j$ the prior $p_{\mathrm{comb}}(p_j,p_k)$ leaves the syndrome law unchanged, for any finite DEM with priors in $[0,1]$; reason: the decoder sees only the syndrome, so "represented by" means the same syndrome law; this is the map's atom res-pcomb.merge.
-- source:
--   Ye, Maksymov, Delfosse, arXiv:2608.25027v2, Combined prior p_comb (Sec. II C, PDF 4), p. 4

import Mathlib
import Definitions.hex_3a.hex_6c.Def_MegaQuOpDecoder_DEM

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset

namespace MegaQuOpDecoder

/-- Sec. II C, p. 4 — the combined prior `p_comb`.

(a) For two independent events `A`, `B` of a probability space with probabilities `p₁`, `p₂`,
the probability that exactly one of them occurs is `p₁ (1 - p₂) + p₂ (1 - p₁)`.

(b) In any DEM whose mechanisms `j ≠ k` have identical detector columns, deleting column `k`
and giving `j` the prior `p_comb(p_j, p_k)` leaves the syndrome law unchanged: the two
mechanisms are represented by a single error variable with the combined prior. -/
theorem pcomb_merge {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {D E : Type*} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E] :
    (∀ A B : Set Ω, MeasurableSet A → MeasurableSet B → IndepSet A B μ →
        μ.real ((A \ B) ∪ (B \ A)) = μ.real A * (1 - μ.real B) + μ.real B * (1 - μ.real A)) ∧
    (∀ (M : DEM D E), M.IsValid → ∀ j k : E, j ≠ k → (∀ d, M.check d j = M.check d k) →
        ∀ s : D → ZMod 2,
          M.syndromeLaw s =
            DEM.syndromeLaw
              (⟨M.check.submatrix id (Subtype.val : {e : E // e ≠ k} → E),
                fun e => if e.1 = j then pComb (M.prior j) (M.prior k) else M.prior e.1⟩ :
                DEM D {e : E // e ≠ k}) s) := by sorry

end MegaQuOpDecoder
