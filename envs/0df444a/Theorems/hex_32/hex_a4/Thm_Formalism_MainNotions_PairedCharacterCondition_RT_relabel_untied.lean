-- Prove2me | Theorems.hex_32.hex_a4.Thm_Formalism_MainNotions_PairedCharacterCondition_RT_relabel_untied
-- name    : Formalism.MainNotions.PairedCharacterCondition.RT.relabel_untied
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:36:20.239894+00:00
-- url     : https://prove2.me/theorems/32a4eb1e-1f60-532d-8259-c225ee0ff6c1
-- title:
--   RT: relabel untied
-- statement:
--   The RT construction uses the relabel untied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FourthHypothesisOfLifting.lean#L386-L388
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FourthHypothesisOfLifting.lean#L386-L388

import Definitions.hex_55.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_PairedCharacterCondition
import Definitions.hex_8c.hex_ef.Def_Formalism_PadicSubsetSums_CentralIdempotents_GaloisConjCentralIdempotent
import Definitions.hex_3a.hex_4f.Def_Formalism_PadicSubsetSums_CentralIdempotents_HCDisjointO
import Definitions.hex_2c.hex_96.Def_Formalism_SharpRestriction_LevelLetterCocycles_FourthHypothesisOfLifting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PairedCharacterCondition Formalism.MainNotions.PairedCharacterCondition.RT
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  Polynomial CategoryTheory Formalism.MainNotions.PairedCharacterCondition
open Formalism.IrreducibleCountingLemmas.TYPES

theorem Formalism.MainNotions.PairedCharacterCondition.RT.relabel_untied {g : ℕ} [Fact g.Prime] (h2 : (2 : ZMod g) ≠ 0) (L : LzData g)
    {C : LabelConv (ZMod g)} (O : LabelMap (ZMod g) C) (hL : HCLabelO O) (hM : LabelMulO O)
    (hT : TranspO O) (hD : HCDisjointO O) : IsEmpty (LzTie O (relabel h2 L)) := by sorry
