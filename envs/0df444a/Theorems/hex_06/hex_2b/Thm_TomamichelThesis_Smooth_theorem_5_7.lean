-- Prove2me | Theorems.hex_06.hex_2b.Thm_TomamichelThesis_Smooth_theorem_5_7
-- name    : TomamichelThesis.Smooth.theorem_5_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T15:24:43.36196+00:00
-- url     : https://prove2.me/theorems/062b5fe8-e1e4-5d35-a13e-7b2f511ad4a4
-- title:
--   Theorem 5.7 — generalized data processing for H^ε_min (sub-unital TNI map on A, TNI maps on B, C) and H^ε_max (TP maps) (corrected: Def. 5.2's inner H^ε read as H)
-- statement:
--   Let $\varepsilon\ge0$ and $\rho\in\mathcal S_\le(\mathcal H_{ABC})$ with $\varepsilon<\sqrt{\operatorname{tr}\rho}$. Let $\mathcal E$ be a sub-unital and trace non-increasing CPM from $\mathcal H_A$ to $\mathcal H_{A'}$, $\mathcal F$ a trace non-increasing CPM from $\mathcal H_B$ to $\mathcal H_{B'}$ and $\mathcal G$ a trace non-increasing CPM from $\mathcal H_C$ to $\mathcal H_{C'}$, and let $\tau_{A'B'C'}=(\mathcal G\circ\mathcal F\circ\mathcal E)[\rho_{ABC}]$. Then:
--
--   1. if $\varepsilon<\sqrt{\operatorname{tr}\tau}$, then $H^\varepsilon_{\min}(A|B)_\rho\le H^\varepsilon_{\min}(A'|B')_\tau$;
--   2. if moreover $\mathcal E$, $\mathcal F$ and $\mathcal G$ are trace preserving, then $H^\varepsilon_{\max}(A|B)_\rho\le H^\varepsilon_{\max}(A'|B')_\tau$.
--
--   The entropies are those of the marginals $\rho_{AB}=\operatorname{tr}_C\rho_{ABC}$ and $\tau_{A'B'}=\operatorname{tr}_{C'}\tau_{A'B'C'}$.
--
--   Differences from the source:
--   - correction: Definition 5.2 (p. 74): $H^\varepsilon_{\min}(A|B)_\rho:=\max_{\tilde\rho}H^\varepsilon_{\min}(A|B)_{\tilde\rho}$, $H^\varepsilon_{\max}(A|B)_\rho:=\min_{\tilde\rho}H^\varepsilon_{\max}(A|B)_{\tilde\rho}$ (smooth entropy inside its own definition) → `smoothHmin ε ρ = sSup (Hmin '' epsBall ε ρ)`, `smoothHmax ε ρ = sInf (Hmax '' epsBall ε ρ)` (non-smooth $H_{\min}$, $H_{\max}$ inside); reason: typo: the printed definition is circular; the text right after it (p. 74, PDF 80) says 'there exists a state $\tilde\rho_{AB}\in B^\varepsilon(\rho_{AB})$ such that $H^\varepsilon_{\min}(A|B)_\rho=H_{\min}(A|B)_{\tilde\rho}$' and 'we recover the non-smooth min-entropy in the limit $\varepsilon=0$'; every proof of the chapter (e.g. Theorem 5.7, p. 79) uses this reading. Excludes nothing
--   - encoding: $\varepsilon\ge0$ (Theorem 5.7) under the chapter's standing assumption $\varepsilon<\sqrt{\operatorname{tr}\rho}$ for every state whose smooth entropy is taken → hypotheses `ε < √tr ρ` and, for the min-entropy clause, `ε < √tr τ` (in the trace preserving clause $\operatorname{tr}\tau=\operatorname{tr}\rho$, so it is automatic); reason: standing assumption of Section 5.2.1 (p. 73): the ε-ball, and so every smooth entropy, is defined only for $0\le\varepsilon<\sqrt{\operatorname{tr}\rho}$ (Definition 5.1); the hypothesis only excludes cases where the source's quantity is undefined
--   - encoding: max / min over the compact $\varepsilon$-ball → real `sSup` / `sInf` of the image of the ball; reason: the ball is nonempty (it contains the state) and compact and the entropies are continuous and bounded on it under the stated hypotheses (Property i, p. 73), so the supremum and infimum are the attained maximum and minimum
--   - encoding: finite-dimensional Hilbert spaces and operators on them; CPMs → `Matrix n n ℂ` over finite index types, multipartite systems as product index types (Kronecker order), operator inequality $X\le Y$ as `(Y - X).PosSemidef`, partial traces `WildeQIT.partialTraceRight`/`partialTraceLeft`; a CPM as a finite Kraus family $E[X]=\sum_k E_kXE_k^\dagger$; reason: Lean convention; every CPM between finite-dimensional spaces has a Kraus representation (Lemma 2.3, p. 33) and conversely; same instances
-- source:
--   M. Tomamichel, A Framework for Non-Asymptotic Quantum Information Theory, arXiv:1203.2142v2, Theorem 5.7, p. 79

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_9d.hex_1f.Def_TomamichelThesis_Smooth_Operators
import Definitions.hex_a8.hex_ee.Def_TomamichelThesis_Smooth_Entropies

open Matrix
open scoped Kronecker ComplexOrder

namespace TomamichelThesis.Smooth

/-- **Theorem 5.7** (Generalized Data Processing), arXiv:1203.2142v2, p. 79. Let `ε ≥ 0`,
`ρ ∈ S≤(H_ABC)` with `ε < √tr ρ` (standing assumption of Section 5.2.1, p. 73), `E` a sub-unital
and trace non-increasing CPM from `H_A` to `H_{A′}`, `F` a trace non-increasing CPM from `H_B` to
`H_{B′}` and `G` a trace non-increasing CPM from `H_C` to `H_{C′}`, and
`τ_{A′B′C′} = (G ∘ F ∘ E)[ρ_ABC]`. Then (when `ε < √tr τ`, so that `B^ε(τ_{A′B′})` is defined)
`H^ε_min(A|B)_ρ ≤ H^ε_min(A′|B′)_τ`; and if `E`, `F` and `G` are also trace preserving,
`H^ε_max(A|B)_ρ ≤ H^ε_max(A′|B′)_τ`. The smooth entropies are those of the marginals
`ρ_AB = tr_C ρ_ABC` and `τ_{A′B′} = tr_{C′} τ_{A′B′C′}`. -/
theorem theorem_5_7 {a b c a' b' c' κE κF κG : Type}
    [Fintype a] [Fintype b] [Fintype c] [Fintype a'] [Fintype b'] [Fintype c']
    [Fintype κE] [Fintype κF] [Fintype κG]
    [DecidableEq a] [DecidableEq b] [DecidableEq c] [DecidableEq a'] [DecidableEq b']
    [DecidableEq c']
    (ε : ℝ) (hε : 0 ≤ ε) (ρ : Matrix ((a × b) × c) ((a × b) × c) ℂ) (hρ : TomamichelThesis.MinMax.IsSubnormalized ρ)
    (hερ : ε < Real.sqrt ρ.trace.re)
    (E : κE → Matrix a' a ℂ) (F : κF → Matrix b' b ℂ) (G : κG → Matrix c' c ℂ)
    (hEsu : TomamichelThesis.MinMax.IsSubUnital E) (hEtni : TomamichelThesis.MinMax.IsTraceNonIncreasing E) (hFtni : TomamichelThesis.MinMax.IsTraceNonIncreasing F)
    (hGtni : TomamichelThesis.MinMax.IsTraceNonIncreasing G) :
    (ε < Real.sqrt (TomamichelThesis.MinMax.krausMap (tripleKraus E F G) ρ).trace.re →
      smoothHmin ε (WildeQIT.partialTraceRight ρ) ≤
        smoothHmin ε (WildeQIT.partialTraceRight (TomamichelThesis.MinMax.krausMap (tripleKraus E F G) ρ))) ∧
    (IsTracePreserving E → IsTracePreserving F → IsTracePreserving G →
      smoothHmax ε (WildeQIT.partialTraceRight ρ) ≤
        smoothHmax ε (WildeQIT.partialTraceRight (TomamichelThesis.MinMax.krausMap (tripleKraus E F G) ρ))) := by sorry

end TomamichelThesis.Smooth
