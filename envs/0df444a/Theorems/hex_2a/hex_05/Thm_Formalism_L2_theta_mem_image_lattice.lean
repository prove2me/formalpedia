-- Prove2me | Theorems.hex_2a.hex_05.Thm_Formalism_L2_theta_mem_image_lattice
-- name    : Formalism.L2.theta_mem_image_lattice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:43:32.362158+00:00
-- url     : https://prove2.me/theorems/2a0510f7-d33d-5b76-acf6-c59bb8e16b07
-- title:
--   L2: theta mem image lattice
-- statement:
--   The L2 construction uses the theta mem image lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/Choice.lean#L599-L606
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/Choice.lean#L599-L606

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
variable (D : D7)

theorem Formalism.L2.theta_mem_image_lattice (E : IntegralHeckeForms.XD D) (h7 : IntegralHeckeForms.adm7 D E) (i : D.ntw.Tw) (hi : D.ntw.NonzeroIndexPlace i) (j : ℕ) (hj : j ∈ Finset.Icc 1 D.R.m)
    (b : Bool) (a : D.nexp.Dat i j b) (ha : a ∈ E.Dat0 i j b) :
    (1 : D.ntw.Ok i 0) ⊗ₜ[D.ntw.O i] D.nexp.th i j b a ∈
      (D.nexp.MtLat i j b 0 ∅ 1).map (D.nexp.thP i j b 0 ∅ 1) := by sorry
