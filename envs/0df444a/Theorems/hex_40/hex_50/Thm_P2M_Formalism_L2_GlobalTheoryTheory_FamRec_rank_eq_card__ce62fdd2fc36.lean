-- Prove2me | Theorems.hex_40.hex_50.Thm_P2M_Formalism_L2_GlobalTheoryTheory_FamRec_rank_eq_card__ce62fdd2fc36
-- name    : P2M_Formalism_L2_GlobalTheoryTheory_FamRec_rank_eq_card__ce62fdd2fc36
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:58:12.511033+00:00
-- url     : https://prove2.me/theorems/40500f99-3db1-5c4d-95a3-be6aa1360970
-- title:
--   P2 M Formalism L2 Global Theory Theory Fam Rec rank eq card  ce62fdd2fc36: P2 M Formalism L2 Global Theory Theory Fam Rec rank eq card  ce62fdd2fc36
-- statement:
--   The P2 M Formalism L2 Global Theory Theory Fam Rec rank eq card  ce62fdd2fc36 construction uses the P2 M Formalism L2 Global Theory Theory Fam Rec rank eq card  ce62fdd2fc36 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L963-L966
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L963-L966

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D)

theorem P2M_Formalism_L2_GlobalTheoryTheory_FamRec_rank_eq_card__ce62fdd2fc36 {K : Type} [Field K] [NumberField K] [StarRing K] (A : HLat K)
    (h : Submodule.span K (A.L : Set A.V) = ⊤) : A.rank = Fintype.card A.ι := by sorry

alias «Formalism».«L2».«GlobalTheoryTheory».«FamRec».«rank_eq_card'» := P2M_Formalism_L2_GlobalTheoryTheory_FamRec_rank_eq_card__ce62fdd2fc36
