-- Prove2me | Theorems.hex_38.hex_e8.Thm_GlobalTheory_Mem_WeilEqRank_exists_weilFun_eqRank
-- name    : GlobalTheory.Mem.WeilEqRank.exists_weilFun_eqRank
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T19:02:40.124398+00:00
-- url     : https://prove2.me/theorems/38e8e73b-3718-5ff6-b870-3c9feb93e64a
-- title:
--   Weil Eq Rank: exists weil Fun eq Rank
-- statement:
--   The Weil Eq Rank construction uses the exists weil Fun eq Rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqualRankSplittingCharsAdmissibleMulRight.lean#L26-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqualRankSplittingCharsAdmissibleMulRight.lean#L26-L51

import Mathlib
import Definitions.hex_49.hex_28.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSplittingCharacterSelf
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ec.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterInfinityExponentGroupLaws
import Definitions.hex_a2.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqualRankSplittingCharsAdmissibleMulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.WeilEqRank
variable {D : D7}

theorem GlobalTheory.Mem.WeilEqRank.exists_weilFun_eqRank : ∀ D : D7, WeilEx D → WeilOnEqEx D → WeilTwEq D → ∀ ψ, IsStdChar D ψ (-1) →
    ∃ Wf : WeilFun D ψ, Wf.EqRank := by sorry
