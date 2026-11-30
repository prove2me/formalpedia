-- Prove2me | Theorems.hex_18.hex_ec.Thm_OAI_CirculantHadamard_binary_signed_product_residue_one
-- name    : OAI.CirculantHadamard.binary_signed_product_residue_one
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T09:45:44.246315+00:00
-- url     : https://prove2.me/theorems/18ec726f-03cf-403c-b6c9-d30e64607b96
-- title:
--   Signed products of residue-one units have residue one
-- statement:
--   Let $\varphi:O\to k$ be a ring homomorphism into a field, $s$ a finite index set, $u_j$ units of $O$ with $\varphi(u_j)=1$ for $j\in s$, and $\varepsilon_j\in\mathbb Z$. Then
--   $$
--   \varphi\Bigl(\prod_{j\in s}u_j^{\varepsilon_j}\Bigr)=1,
--   $$
--   with negative powers formed in the unit group.
--
--   The units with residue one form a subgroup, so they are closed under arbitrary signed products.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/LinearAlgebra/CirculantHadamard/BinaryResidue.lean#L116-L135

import Mathlib
import Definitions.hex_ba.hex_8a.Def_CirculantHadamard
import Definitions.hex_05.hex_b1.Def_OAI_LinearAlgebra_CirculantHadamard_Basic
import Definitions.hex_2b.hex_35.Def_OAI_LinearAlgebra_CirculantHadamard_Witnesses
import Definitions.hex_d4.hex_29.Def_OAI_LinearAlgebra_CirculantHadamard_MatrixBridge
import Definitions.hex_ef.hex_0d.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicRing
import Definitions.hex_1d.hex_30.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicNorm
import Definitions.hex_c9.hex_96.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicProjection
import Definitions.hex_bd.hex_87.Def_OAI_LinearAlgebra_CirculantHadamard_LocalDVR
import Definitions.hex_9a.hex_08.Def_OAI_LinearAlgebra_CirculantHadamard_IntegerTwoLocal
import Definitions.hex_41.hex_e2.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicEvaluation
import Definitions.hex_62.hex_51.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicPolynomial
import Definitions.hex_8b.hex_3c.Def_OAI_LinearAlgebra_CirculantHadamard_RamifiedConjugation
import Definitions.hex_16.hex_50.Def_OAI_LinearAlgebra_CirculantHadamard_CyclotomicIntegerEvaluation
import Definitions.hex_50.hex_53.Def_OAI_LinearAlgebra_CirculantHadamard_DyadicRemainder
import Definitions.hex_b8.hex_11.Def_OAI_LinearAlgebra_CirculantHadamard_RamifiedEisenstein
import Definitions.hex_9c.hex_b3.Def_OAI_LinearAlgebra_CirculantHadamard_RamifiedLocal
import Definitions.hex_ea.hex_84.Def_OAI_LinearAlgebra_CirculantHadamard_OrderHalving
import Definitions.hex_7b.hex_37.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryBlocks
import Definitions.hex_ed.hex_7f.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryCoefficients
import Definitions.hex_01.hex_5e.Def_OAI_LinearAlgebra_CirculantHadamard_CyclotomicRings
import Definitions.hex_79.hex_77.Def_OAI_LinearAlgebra_CirculantHadamard_PrimeComponents
import Definitions.hex_e9.hex_ea.Def_OAI_LinearAlgebra_CirculantHadamard_PrimeCharacterEvaluations
import Definitions.hex_4e.hex_6c.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryEvaluation
import Definitions.hex_a1.hex_f9.Def_OAI_LinearAlgebra_CirculantHadamard_LocalizationMaps
import Definitions.hex_7e.hex_a2.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryLocalization
import Definitions.hex_0f.hex_b0.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryLocalRing
import Definitions.hex_c4.hex_c9.Def_OAI_LinearAlgebra_CirculantHadamard_AlternatingProducts
import Definitions.hex_0a.hex_6a.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryProductTransport
import Definitions.hex_fc.hex_46.Def_OAI_LinearAlgebra_CirculantHadamard_FirstOrderResidue
import Definitions.hex_53.hex_b8.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryResidue

open OAI OAI.CirculantHadamard
universe uO uk uIota
open scoped BigOperators
variable {O : Type uO} [CommRing O]
variable {k : Type uk} [Field k] [charTwo : CharP k 2]

omit charTwo in
theorem OAI.CirculantHadamard.binary_signed_product_residue_one [CharP k 2] {ι : Type uIota}
    (φ : O →+* k) (s : Finset ι) (u : ι → Oˣ) (ε : ι → ℤ)
    (hu : ∀ j ∈ s, φ (u j : O) = 1) :
    φ ((∏ j ∈ s, (u j) ^ (ε j) : Oˣ) : O) = 1 := by sorry
