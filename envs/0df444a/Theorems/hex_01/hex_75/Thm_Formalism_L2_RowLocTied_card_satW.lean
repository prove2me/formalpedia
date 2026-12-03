-- Prove2me | Theorems.hex_01.hex_75.Thm_Formalism_L2_RowLocTied_card_satW
-- name    : Formalism.L2.RowLocTied.card_satW
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T04:47:23.723065+00:00
-- url     : https://prove2.me/theorems/0175e8c0-7cf5-5ee9-b7e3-646a99c7a3b3
-- title:
--   Row Loc Tied: card sat W
-- statement:
--   The Row Loc Tied construction uses the card sat W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GaloisLevelStructure/TiedRowLoc.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GaloisLevelStructure/TiedRowLoc.lean#L21-L26

import Definitions.hex_28.hex_19.Def_Formalism_LocalToGlobal_GaloisLevelStructure_NGalTied
import Definitions.hex_f6.hex_c4.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsRowLoc
import Definitions.hex_43.hex_41.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedRowLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain
open Formalism Formalism.L2
variable {D : D7} {lp : LPTiedPlaceholder D} {F : RowFrame D}

theorem Formalism.L2.RowLocTied.card_satW (h : RowLocTied D lp F) (i : D.nd.Loc) (σ : D.what₂.FT) v (w : PlE D.host) (hw : NG.OverPl w v)
    (Dv : InertDatum D.host.E D.R.r v w) (hα : ∃ α, NG.SatAtS (F.rep σ).S Dv α) :
    Multiset.card (D.naut.satW i σ w) = D.R.r / 2 := by sorry
