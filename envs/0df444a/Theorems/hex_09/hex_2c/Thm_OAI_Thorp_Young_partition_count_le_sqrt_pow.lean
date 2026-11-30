-- Prove2me | Theorems.hex_09.hex_2c.Thm_OAI_Thorp_Young_partition_count_le_sqrt_pow
-- name    : OAI.Thorp.Young.partition_count_le_sqrt_pow
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-16T04:32:03.007951+00:00
-- url     : https://prove2.me/theorems/092c81ee-a27e-4090-b526-f01545919ccd
-- title:
--   The partition bound $p(n)\le(n+1)^{2\lfloor\sqrt n\rfloor}$
-- statement:
--   For a natural number $n$, let $p(n)$ be the number of partitions of $n$, i.e. of finite multisets of positive integers with sum $n$ (so $p(0)=1$). Then for every $n\ge 0$,
--
--   $$
--   p(n)\le(n+1)^{2\lfloor\sqrt{n}\rfloor}.
--   $$
--
--   Equivalently $\log p(n)\le 2\sqrt{n}\,\log(n+1)$, so the number of partitions grows subexponentially. This crude but explicit bound suffices whenever a sum over the partitions of $n$, such as a sum over the irreducible representations of the symmetric group $S_n$, has terms that decay exponentially in $n$: the number of terms is then negligible.
--
--   **Formalization Note** $p(n)$ is `Fintype.card (Nat.Partition n)` and $\lfloor\sqrt n\rfloor$ is the integer square root `Nat.sqrt n`.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Probability/ThorpShuffle/PartitionBounds.lean#L136-L170

import Mathlib
import Definitions.hex_37.hex_c0.Def_ThorpFirstReciprocal
import Definitions.hex_d3.hex_45.Def_OAI_Probability_ThorpShuffle_Model
import Definitions.hex_2c.hex_04.Def_OAI_Probability_ThorpShuffle_PairAveraging
import Definitions.hex_9b.hex_c9.Def_OAI_Probability_ThorpShuffle_Walsh
import Definitions.hex_5e.hex_d8.Def_OAI_Probability_ThorpShuffle_Support
import Definitions.hex_89.hex_d6.Def_OAI_Probability_ThorpShuffle_ConditionalFlow
import Definitions.hex_24.hex_e8.Def_OAI_Probability_ThorpShuffle_FiniteExpectation
import Definitions.hex_95.hex_82.Def_OAI_Probability_ThorpShuffle_WalshFlow
import Definitions.hex_5f.hex_14.Def_OAI_Probability_ThorpShuffle_FreshCoins
import Definitions.hex_9d.hex_a7.Def_OAI_Probability_ThorpShuffle_HalfHistories
import Definitions.hex_59.hex_ad.Def_OAI_Probability_ThorpShuffle_NoiseEnergy
import Definitions.hex_51.hex_29.Def_OAI_Probability_ThorpShuffle_EnergyDecay
import Definitions.hex_db.hex_b3.Def_OAI_Probability_ThorpShuffle_MarginalEnergy
import Definitions.hex_6d.hex_67.Def_OAI_Probability_ThorpShuffle_ConditionalLaw
import Definitions.hex_70.hex_af.Def_OAI_Probability_ThorpShuffle_TaggedCompletion
import Definitions.hex_14.hex_d1.Def_OAI_Probability_ThorpShuffle_Reachability
import Definitions.hex_e2.hex_4d.Def_OAI_Probability_ThorpShuffle_Cyclic
import Definitions.hex_ac.hex_0e.Def_OAI_Probability_ThorpShuffle_Tableaux
import Definitions.hex_92.hex_ed.Def_OAI_Probability_ThorpShuffle_Specht
import Definitions.hex_6a.hex_97.Def_OAI_Probability_ThorpShuffle_Polytabloids
import Definitions.hex_ff.hex_ed.Def_OAI_Probability_ThorpShuffle_Irreducibility
import Definitions.hex_cf.hex_e7.Def_OAI_Probability_ThorpShuffle_Classification
import Definitions.hex_d0.hex_a1.Def_OAI_Probability_ThorpShuffle_LinearExtensions
import Definitions.hex_9d.hex_c0.Def_OAI_Probability_ThorpShuffle_ExtensionBounds
import Definitions.hex_47.hex_72.Def_OAI_Probability_ThorpShuffle_PartitionBounds

open OAI OAI.Thorp OAI.Thorp.Young
open scoped BigOperators ComplexConjugate InnerProductSpace
open Filter
open scoped Classical

theorem OAI.Thorp.Young.partition_count_le_sqrt_pow (n : ℕ) :
    Fintype.card (Nat.Partition n) ≤ (n + 1) ^ (2 * Nat.sqrt n) := by sorry
