-- Prove2me | Theorems.hex_09.hex_8d.Thm_Formalism_MainNotions_JumpSetsAlt_isBlock_tightSh
-- name    : Formalism.MainNotions.JumpSetsAlt.isBlock_tightSh
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:11:04.235422+00:00
-- url     : https://prove2.me/theorems/098d754c-d147-5f74-86ad-5b1f799f9724
-- title:
--   Jump Sets Alt: is Block tight Sh
-- statement:
--   The Jump Sets Alt construction uses the is Block tight Sh property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JumpSets.lean#L442-L445
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JumpSets.lean#L442-L445

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_e2.hex_68.Def_Formalism_SharpRestriction_Divisibility_JumpSets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.JumpSetsAlt
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.UG TensorProduct Finset NumberField IsDedekindDomain
attribute [instance] Prov.instO Prov.domO Prov.dvrO Prov.czO Prov.algZ Prov.topO Prov.instGf Prov.instHk Prov.algHk
  Prov.modHk Prov.towHk
variable {D : D7}

theorem Formalism.MainNotions.JumpSetsAlt.isBlock_tightSh (X : Prov D) (l : ℕ) [Fact l.Prime] (h : ℕ) (c : X.Lev l) (mt : Ideal (X.Hk l c)) (kc : ℕ)
    (U : D.what₂.Tau → Fin D.R.nV → ℤ) (sh : D.what₂.Tau → ShapeData) :
    IsBlock X l h c mt (fun τ => tightSh kc (U τ) (sh τ)) ↔ IsBlock X l h c mt sh := by sorry
