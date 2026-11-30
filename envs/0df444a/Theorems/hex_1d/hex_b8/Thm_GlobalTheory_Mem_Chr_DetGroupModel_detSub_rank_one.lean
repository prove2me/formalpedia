-- Prove2me | Theorems.hex_1d.hex_b8.Thm_GlobalTheory_Mem_Chr_DetGroupModel_detSub_rank_one
-- name    : GlobalTheory.Mem.Chr.DetGroupModel.detSub_rank_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:48:09.204155+00:00
-- url     : https://prove2.me/theorems/1db894d0-0a0f-55a0-a4fd-f892ef5731ce
-- title:
--   Det Group Model: det Sub rank one
-- statement:
--   The Det Group Model construction uses the det Sub rank one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/DeterminantCharacterUnitaryApply.lean#L101-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/DeterminantCharacterUnitaryApply.lean#L101-L114

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_92.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PowEqOneOfUnitary
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DeterminantCharacterUnitaryApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Chr.DetGroupModel
variable {L : Type} [Field L] [NumberField L]

theorem GlobalTheory.Mem.Chr.DetGroupModel.detSub_rank_one (u : L) :
    detSub (Submodule.span (𝓞 L) {(fun _ => u : Fin 1 → L)}) = Submodule.span (𝓞 L) {u} := by sorry
