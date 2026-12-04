-- Prove2me | Theorems.hex_23.hex_73.Thm_GlobalTheory_hv_map_embedding
-- name    : GlobalTheory.hv_map_embedding
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:56:35.7862+00:00
-- url     : https://prove2.me/theorems/23738e27-9508-5431-8c3f-309813b743a9
-- title:
--   Global Theory: hv map embedding
-- statement:
--   The Global Theory construction uses the hv map embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodPartLevelFormInfinitePlaceEqClassSum.lean#L9-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodPartLevelFormInfinitePlaceEqClassSum.lean#L9-L20

import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_ec.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodPartLevelFormInfinitePlaceEqClassSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Col Matrix
open scoped ComplexOrder
noncomputable section
open GlobalTheory

theorem GlobalTheory.hv_map_embedding : ∀ {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type} (B : BlockDat K G Pl0) (ℓ : Lvl K G) (v0 : InfinitePlace K) (s : ℕ), BlockHyp B ℓ v0 s → ∀ v : InfinitePlace K, (B.HV ℓ).map v.embedding = ((Nat.card ℓ.P : ℂ)⁻¹) • (((B.vE ℓ).map v.embedding).conjTranspose * B.S.H.map v.embedding * (B.vE ℓ).map v.embedding) := by sorry
