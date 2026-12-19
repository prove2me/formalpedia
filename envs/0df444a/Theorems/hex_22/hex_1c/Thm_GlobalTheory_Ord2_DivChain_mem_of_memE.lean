-- Prove2me | Theorems.hex_22.hex_1c.Thm_GlobalTheory_Ord2_DivChain_mem_of_memE
-- name    : GlobalTheory.Ord2.DivChain.mem_of_memE
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T11:38:54.907873+00:00
-- url     : https://prove2.me/theorems/221ce42f-17d0-52f6-8e6c-a4b4f6dec490
-- title:
--   Div Chain: mem of mem E
-- statement:
--   The Div Chain construction uses the mem of mem E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DivisibleOrdinarySelmerChainExistsIntegralRepres.lean#L20-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DivisibleOrdinarySelmerChainExistsIntegralRepres.lean#L20-L60

import Mathlib
import Definitions.hex_98.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowMulMemAdd
import Definitions.hex_51.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductCoboundaryMod
import Definitions.hex_38.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_NormO
import Definitions.hex_70.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DivisibleOrdinarySelmerChainExistsIntegralRepres
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.DivChain
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Ord2.DivChain.mem_of_memE (c : Coef l) {x : Qbar l} (hx : MemE c x) (h1 : ‖x‖ ≤ 1) : x ∈ c.O := by sorry
