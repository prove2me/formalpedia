-- Prove2me | Theorems.hex_2d.hex_95.Thm_Formalism_L2_twInAll_ok_iff
-- name    : Formalism.L2.twInAll_ok_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:43:33.959355+00:00
-- url     : https://prove2.me/theorems/2d952f75-30c0-5198-9e56-f8fe53c6cebd
-- title:
--   L2: tw In All ok iff
-- statement:
--   The L2 construction uses the tw In All ok iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/Choice.lean#L457-L460
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/Choice.lean#L457-L460

import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_e1.hex_cc.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_WittCoreInclusionMulVecMemLatticeCompletionAtPla
import Definitions.hex_5c.hex_cb.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsGoodPlacesEveryConjugate
import Definitions.hex_b1.hex_91.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_Choice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open Formalism Formalism.L2
variable {D : D7} {C : NChoice D} {I : TwIn D} {Av : TwAv D}

theorem Formalism.L2.twInAll_ok_iff (D : D7) (N0 : D.ntw.Tw → ℕ) (i : D.ntw.Tw) :
    (twInAll D N0).Ok i ↔ ∀ j ∈ Finset.Icc 1 D.R.m, ∀ b : Bool,
      IntegralHeckeForms.FullRk D.nexp (IntegralHeckeForms.ExpDat.all D.nexp) i j b ((IntegralHeckeForms.ExpDat.all D.nexp).Dat0 i j b) ∧
        ∃ S, IntegralHeckeForms.BasisOf D.nexp i j b ((IntegralHeckeForms.ExpDat.all D.nexp).Dat0 i j b) S := by sorry
