-- Prove2me | Theorems.hex_44.hex_68.Thm_PositivityTheory_HtPt_Rd_IsChain_sub
-- name    : PositivityTheory.HtPt.Rd.IsChain.sub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:18:20.093437+00:00
-- url     : https://prove2.me/theorems/4468c8ae-8765-5b83-a75d-a66b7be9f54e
-- title:
--   Is Chain: sub
-- statement:
--   The Is Chain construction uses the sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RdChain.lean#L50-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RdChain.lean#L50-L70

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_aa.hex_ff.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RdBase
import Definitions.hex_f2.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerCharacterExistsStatement
import Definitions.hex_c6.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderSubgroupRestrictionStatement
import Definitions.hex_b6.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderSubgroupTranslationStatement
import Definitions.hex_83.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderFundamentalIdealStatement
import Definitions.hex_c4.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderSubgroupCharactersStatement
import Definitions.hex_65.hex_8b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RdChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rd
variable {F : Type} [Field F] {N : Type} [AddCommGroup N] [Module F N]
open Classical

theorem PositivityTheory.HtPt.Rd.IsChain.sub {n : ℕ} {K : ℕ → Submodule F N} {t : ℕ → N} (h : IsChain n K t) (j : ℕ) :
    IsChain (min j n) (fun i => (K i).comap (K j).subtype)
      (fun i => if hi : t i ∈ K j then ⟨t i, hi⟩ else 0) := by sorry
