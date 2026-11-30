-- Prove2me | Theorems.hex_17.hex_95.Thm_OAI_ShortEgyptian_holder_density
-- name    : OAI.ShortEgyptian.holder_density
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-16T00:37:20.207989+00:00
-- url     : https://prove2.me/theorems/1795c739-7cd2-46d8-b0a7-8ae069ff0a1e
-- title:
--   Hölder bound for a sum in terms of an $r$-th moment bound and a density
-- statement:
--   Let $H$ be a finite set, $f$ a real-valued function with $f(i)\ge0$ for every $i\in H$, $r\ge2$ an integer, and $Y,E$ real numbers with $Y>0$.
--
--   **Theorem.** If
--
--   $$\sum_{i\in H}f(i)^r\le Y\,e^{E},$$
--
--   then
--
--   $$\sum_{i\in H}f(i)\le Y\,e^{E/r}\Big(\frac{|H|}{Y}\Big)^{1-1/r}.$$
--
--   The bound converts a control of the $r$-th moment of $f$ over $H$ into a control of its first moment, with a gain given by the power $1-1/r$ of the relative size (density) $|H|/Y$. In the construction of short Egyptian fraction expansions it is applied with $Y$ a level of the descent and $H$ the exceptional set at that level, to bound sums of divisor-counting functions over the exceptional set in terms of its density.
--
--   **Formalization Note** $H$ is a `Finset` of an arbitrary type, $f$ is defined on the whole type but is assumed nonnegative only on $H$, and the power with exponent $1-1/r$ is the real power `Real.rpow` of the nonnegative number $|H|/Y$.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/NumberTheory/ShortEgyptian/Holder.lean#L23-L40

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

open OAI OAI.ShortEgyptian
universe uι
attribute [local instance] scaleFinDecidableEq
open scoped BigOperators
open Finset Classical

theorem OAI.ShortEgyptian.holder_density {ι : Type uι} (H : Finset ι) (f : ι → ℝ) (r : ℕ) (hr : 2 ≤ r)
    (hf : ∀ i ∈ H, 0 ≤ f i) (Y E : ℝ) (hY : 0 < Y)
    (hm : ∑ i ∈ H, (f i)^r ≤ Y*Real.exp E) :
    ∑ i ∈ H, f i ≤ Y*Real.exp (E/(r:ℝ))*((H.card:ℝ)/Y)^(1-1/(r:ℝ)) := by sorry
