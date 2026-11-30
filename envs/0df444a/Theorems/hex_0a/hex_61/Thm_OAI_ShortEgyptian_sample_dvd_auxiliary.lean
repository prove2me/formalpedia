-- Prove2me | Theorems.hex_0a.hex_61.Thm_OAI_ShortEgyptian_sample_dvd_auxiliary
-- name    : OAI.ShortEgyptian.sample_dvd_auxiliary
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-16T00:21:29.963132+00:00
-- url     : https://prove2.me/theorems/0a611ea1-8af6-4ea4-8dd7-b6cb87dae63d
-- title:
--   Every sampled prime product divides the common auxiliary denominator
-- statement:
--   Let $J$ and $R$ be finite sets, $A$ any set, $a\in\mathbb{N}$, $p_0\colon J\to\mathbb{N}$ and $p\colon A\to\mathbb{N}$, and let $(f_k)_{k\in R}$ be a family of maps $f_k\colon J\times\{0,1\}\to A$. Define the *auxiliary denominator*
--
--   $$M=2^{a}\,\prod_{j\in J}p_0(j)\;\prod_{k\in R}\prod_{j\in J}p\bigl(f_k(j,0)\bigr)\,p\bigl(f_k(j,1)\bigr),$$
--
--   and for $k\in R$ and $I\in\{0,1\}^J$ the *sampled product* $t_{f_k}(I)=\prod_{j\in J}p\bigl(f_k(j,I_j)\bigr)$. Then for every $i\in R$ and every $I\in\{0,1\}^J$
--
--   $$
--   t_{f_i}(I)\ \text{ divides }\ M .
--   $$
--
--   No primality, positivity or injectivity is assumed. The lemma shows that every entry of every sampled list is a divisor of one fixed integer $M$, which also contains the factor $2^a$ and the deterministic primes $p_0(j)$. The lists are used in exactly this way, as supplies of divisors of a common denominator.
--
--   **Formalization Note** $M$ is `auxiliaryDenominator a p₀ p f`, $t_{f_i}(I)$ is `sampleProduct p I (f i)`, and $\{0,1\}$ is `Bool` with $0$ = `false` and $1$ = `true`.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/NumberTheory/ShortEgyptian/ListConstruction.lean#L67-L80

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

open OAI OAI.ShortEgyptian
universe uJ uA uR
open scoped BigOperators
open Finset Classical

theorem OAI.ShortEgyptian.sample_dvd_auxiliary {J : Type uJ} {A : Type uA} {R : Type uR} [Fintype J] [Fintype R]
    (a : ℕ) (p₀ : J → ℕ) (p : A → ℕ) (f : R → (J × Bool) → A) (i : R) (I : J → Bool) :
    sampleProduct p I (f i) ∣ auxiliaryDenominator a p₀ p f := by sorry
