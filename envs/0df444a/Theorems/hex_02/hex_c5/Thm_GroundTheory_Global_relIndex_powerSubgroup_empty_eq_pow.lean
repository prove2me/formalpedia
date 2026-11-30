-- Prove2me | Theorems.hex_02.hex_c5.Thm_GroundTheory_Global_relIndex_powerSubgroup_empty_eq_pow
-- name    : GroundTheory.Global.relIndex_powerSubgroup_empty_eq_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:57:14.006101+00:00
-- url     : https://prove2.me/theorems/02c56b50-1744-54fd-b5c2-6d646ac7d31a
-- title:
--   Global: rel Index power Subgroup empty eq pow
-- statement:
--   The Global construction uses the rel Index power Subgroup empty eq pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ExistenceTheorem/IndexRangePowMonoidHomAdicCompletionMulNorm.lean#L58-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ExistenceTheorem/IndexRangePowMonoidHomAdicCompletionMulNorm.lean#L58-L77

import Mathlib
import Definitions.hex_08.hex_b6.Def_GroundTheory_GlobalFields_ExistenceTheorem_PowerIndex
import Definitions.hex_f4.hex_c5.Def_GroundTheory_GlobalFields_ExistenceTheorem_LocalPowers
import Definitions.hex_a1.hex_ac.Def_GroundTheory_GlobalFields_IdeleGroups_IndexFormula
import Definitions.hex_04.hex_de.Def_GroundTheory_GlobalFields_IdeleGroups_IndexProductFormula
import Definitions.hex_7a.hex_0d.Def_GroundTheory_GlobalFields_IdeleGroups_LocalConditionIndex
import Definitions.hex_68.hex_e6.Def_GroundTheory_GlobalFields_ExistenceTheorem_IndexRangePowMonoidHomAdicCompletionMulNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n]

theorem GroundTheory.Global.relIndex_powerSubgroup_empty_eq_pow (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v : HeightOneSpectrum (𝓞 K), (n : 𝓞 K) ∈ v.asIdeal → v ∈ S) :
    (powerSubgroup n (S : Set (HeightOneSpectrum (𝓞 K))) ∅).relIndex
        (sIdeles (S : Set (HeightOneSpectrum (𝓞 K)))) =
      n ^ (2 * (S.card + Fintype.card (InfinitePlace K))) := by sorry
