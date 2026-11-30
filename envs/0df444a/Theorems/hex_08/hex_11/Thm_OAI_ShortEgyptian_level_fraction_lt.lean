-- Prove2me | Theorems.hex_08.hex_11.Thm_OAI_ShortEgyptian_level_fraction_lt
-- name    : OAI.ShortEgyptian.level_fraction_lt
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-16T00:39:23.230884+00:00
-- url     : https://prove2.me/theorems/081186b4-26d3-4d2b-ab2e-4d0cc893a58e
-- title:
--   Numerators below the level $L_j$ are smaller than $M\,Q_j$
-- statement:
--   Fix the constants $d_M=2002\cdot102=204204$, $d_X=d_M+2$ and $d_C=4d_X$. For a real number $S$ let $m(S)=\lfloor S/\log S\rfloor$ (a natural number), define the levels $L_j(S)=\exp\big(d_XS-m(S)\,j/10000\big)$ for $j\in\mathbb N$ (non-increasing in $j$), let $\operatorname{depth}(S)=\big\lceil (d_XS-m(S))/(m(S)/10000)\big\rceil$ (a natural number), and for a natural number $C$ let the level multiplier be $Q_j(S,C)=C$ if $e^S<L_j(S)$ and $Q_j(S,C)=1$ otherwise.
--
--   Let $S$ be a real number satisfying the largeness conditions $\mathrm{ListScale}(S)$, namely $S\ge2$, $\log S\ge100$, $100001\log S\le S$, $10^6\log S\le m(S)$, $P\le\log S$ and $A_0\,32^{P}\le e^{S/4}$, where $P=2^{r}(2r+4)$ and $A_0=(18\cdot3^{r+3})^4\,\big((r+2)!\big)^2\,2^{2r}$ with $r=3d_C$, and finally $\operatorname{depth}(S)\,e^{-m(S)/250}<\tfrac12$. Let $C,M,j,u$ be natural numbers with $e^S<M$ and $e^{d_CS}\le C$. If $u\le L_j(S)$, then
--
--   $$
--   u<M\,Q_j(S,C).
--   $$
--
--   The descent produces short Egyptian fraction expansions of fractions $u/(M\,Q_j)$ level by level. This lemma guarantees that every numerator up to the current level gives a proper fraction $u/(MQ_j)<1$, which is the size condition needed to lift an expansion of a residue back to an expansion of $u/(MQ_j)$.
--
--   **Formalization Note** $\mathrm{ListScale}(S)$ is the structure `ListScale S`; $m(S)$ is `scaleM S` (a natural-number floor), $L_j(S)$ is `level S j`, $Q_j(S,C)$ is `levelMultiplier S C j`, $\operatorname{depth}(S)$ is `depth S` (a natural-number ceiling), and $d_X,d_C$ are `dimX`, `dimC`.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/NumberTheory/ShortEgyptian/DescentSets.lean#L62-L79

import Mathlib
import Definitions.hex_3c.hex_31.Def_ShortEgyptianFractions
import Definitions.hex_b3.hex_24.Def_OAI_NumberTheory_ShortEgyptian_Basic
import Definitions.hex_b1.hex_00.Def_OAI_NumberTheory_ShortEgyptian_FirstDerivative
import Definitions.hex_7a.hex_6d.Def_OAI_NumberTheory_ShortEgyptian_ReciprocalDifferences
import Definitions.hex_c6.hex_de.Def_OAI_NumberTheory_ShortEgyptian_IntervalDifferencing
import Definitions.hex_1b.hex_36.Def_OAI_NumberTheory_ShortEgyptian_IteratedDifferencing
import Definitions.hex_e3.hex_5e.Def_OAI_NumberTheory_ShortEgyptian_ParameterBounds
import Definitions.hex_b6.hex_9c.Def_OAI_NumberTheory_ShortEgyptian_FourierDiscrepancy
import Definitions.hex_f4.hex_b3.Def_OAI_NumberTheory_ShortEgyptian_WindowSpectrum
import Definitions.hex_12.hex_12.Def_OAI_NumberTheory_ShortEgyptian_WindowDiscrepancy
import Definitions.hex_f8.hex_ae.Def_OAI_NumberTheory_ShortEgyptian_EmpiricalDiscrepancy
import Definitions.hex_ae.hex_7f.Def_OAI_NumberTheory_ShortEgyptian_DivisorWeights
import Definitions.hex_e4.hex_7d.Def_OAI_NumberTheory_ShortEgyptian_TruncatedDivisors
import Definitions.hex_3b.hex_df.Def_OAI_NumberTheory_ShortEgyptian_SmoothBounds
import Definitions.hex_92.hex_35.Def_OAI_NumberTheory_ShortEgyptian_DivisorMoments
import Definitions.hex_11.hex_2f.Def_OAI_NumberTheory_ShortEgyptian_PrimeLists
import Definitions.hex_79.hex_d3.Def_OAI_NumberTheory_ShortEgyptian_PrimeProducts
import Definitions.hex_f0.hex_c1.Def_OAI_NumberTheory_ShortEgyptian_HammingDistance
import Definitions.hex_e4.hex_f7.Def_OAI_NumberTheory_ShortEgyptian_SamplePartitions
import Definitions.hex_9d.hex_a4.Def_OAI_NumberTheory_ShortEgyptian_ProductCorrelations
import Definitions.hex_9e.hex_c1.Def_OAI_NumberTheory_ShortEgyptian_ListSelection
import Definitions.hex_cf.hex_95.Def_OAI_NumberTheory_ShortEgyptian_LevelSelection
import Definitions.hex_b6.hex_43.Def_OAI_NumberTheory_ShortEgyptian_ListConstruction
import Definitions.hex_09.hex_aa.Def_OAI_NumberTheory_ShortEgyptian_ScaleGeometry
import Definitions.hex_8a.hex_73.Def_OAI_NumberTheory_ShortEgyptian_ScaleBounds
import Definitions.hex_32.hex_90.Def_OAI_NumberTheory_ShortEgyptian_ResidueSystem
import Definitions.hex_26.hex_53.Def_OAI_NumberTheory_ShortEgyptian_TerminalScale
import Definitions.hex_d8.hex_d3.Def_OAI_NumberTheory_ShortEgyptian_DescentSets

open OAI OAI.ShortEgyptian
attribute [local instance] scaleFinDecidableEq
open scoped BigOperators
open Finset Classical

theorem OAI.ShortEgyptian.level_fraction_lt (S : ℝ) (h : ListScale S) (C M j u : ℕ)
    (hM : Real.exp S < (M:ℝ)) (hC : Real.exp ((dimC:ℝ)*S) ≤ C)
    (hu : (u:ℝ) ≤ level S j) : u < M*levelMultiplier S C j := by sorry
