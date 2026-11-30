-- Prove2me | Theorems.hex_02.hex_20.Thm_P2M_Formalism_MainNotions_N_Inst_T__eq_of_rr_90146a6b0bba
-- name    : P2M_Formalism_MainNotions_N_Inst_T__eq_of_rr_90146a6b0bba
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:33:36.274047+00:00
-- url     : https://prove2.me/theorems/0220c164-15c0-4b4e-886a-83b1b67f0ea9
-- title:
--   P2 M Formalism Main Notions N Inst T  eq of rr 90146a6b0bba: P2 M Formalism Main Notions N Inst T  eq of rr 90146a6b0bba
-- statement:
--   The P2 M Formalism Main Notions N Inst T  eq of rr 90146a6b0bba construction uses the P2 M Formalism Main Notions N Inst T  eq of rr 90146a6b0bba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L1089-L1101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L1089-L1101

import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_26.hex_3a.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_LemmaDetPoly
import Definitions.hex_7f.hex_1c.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_BridgeDet
import Definitions.hex_82.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionEveryLocalisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Inst
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.MainNotions.N
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂)
variable {i : N.Loc} {r : N.X i → (GE N →* GL (Fin R.nV) (N.O i))}
  {ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i))} {π : N.X i} {S : IdempotentChoiceData N i}

theorem P2M_Formalism_MainNotions_N_Inst_T__eq_of_rr_90146a6b0bba (hG : GoodCongruenceObjects N r ρ π S) {x1 x2 : S.X'} (hp : S.p x1 = S.p x2)
    (hrr : ∀ c ∈ Finset.Icc 1 R.t, S.rr c x1 = S.rr c x2) : ∀ f ∈ S.T', f x1 = f x2 := by sorry

alias «Formalism».«MainNotions».«N».«Inst».«T'_eq_of_rr» := P2M_Formalism_MainNotions_N_Inst_T__eq_of_rr_90146a6b0bba
