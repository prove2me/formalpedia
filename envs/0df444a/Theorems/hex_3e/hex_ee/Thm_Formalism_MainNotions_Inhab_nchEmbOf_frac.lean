-- Prove2me | Theorems.hex_3e.hex_ee.Thm_Formalism_MainNotions_Inhab_nchEmbOf_frac
-- name    : Formalism.MainNotions.Inhab.nchEmbOf_frac
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T13:21:29.181265+00:00
-- url     : https://prove2.me/theorems/3eee6214-b1d0-5b24-ae20-896ba30a07c6
-- title:
--   Inhab: nch Emb Of frac
-- statement:
--   The Inhab construction uses the nch Emb Of frac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraEnt.lean#L111-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraEnt.lean#L111-L136

import Definitions.hex_c7.hex_ee.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraKer
import Definitions.hex_42.hex_a8.Def_Formalism_SharpRestriction_InertJacobiLevels_ResCharConj
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_cd.hex_80.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExistsHomOfBasis
import Definitions.hex_02.hex_7b.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraEnt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.MainNotions.G NumberField IsDedekindDomain
open Classical

theorem Formalism.MainNotions.Inhab.nchEmbOf_frac (D : D7) (hLL0 : ∀ x : D.what₂.LL, x ∈ D.LL0) (hc : NTw.TwCover D.ntw) (w : D.what₂.places.Pl)
    (x : D.LL0) (y z : D.ntw.O0 ((nchEmbOf D hLL0 hc).twI w))
    (h : (if (nchEmbOf D hLL0 hc).sd w = true then D.ntw.emb0 ((nchEmbOf D hLL0 hc).twI w)
        else D.ntw.emb0b ((nchEmbOf D hLL0 hc).twI w)) x *
        algebraMap (D.ntw.O0 ((nchEmbOf D hLL0 hc).twI w)) (FractionRing (D.ntw.O0 ((nchEmbOf D hLL0 hc).twI w))) z =
      algebraMap (D.ntw.O0 ((nchEmbOf D hLL0 hc).twI w)) (FractionRing (D.ntw.O0 ((nchEmbOf D hLL0 hc).twI w))) y) :
    (nchEmbOf D hLL0 hc).embW w (x : D.what₂.LL) *
        algebraMap (D.ntw.Ok ((nchEmbOf D hLL0 hc).twI w) 1) (FractionRing (D.ntw.Ok ((nchEmbOf D hLL0 hc).twI w) 1))
          (algebraMap (D.ntw.O ((nchEmbOf D hLL0 hc).twI w)) (D.ntw.Ok ((nchEmbOf D hLL0 hc).twI w) 1)
            (algebraMap (D.ntw.O0 ((nchEmbOf D hLL0 hc).twI w)) (D.ntw.O ((nchEmbOf D hLL0 hc).twI w)) z)) =
      algebraMap (D.ntw.Ok ((nchEmbOf D hLL0 hc).twI w) 1) (FractionRing (D.ntw.Ok ((nchEmbOf D hLL0 hc).twI w) 1))
        (algebraMap (D.ntw.O ((nchEmbOf D hLL0 hc).twI w)) (D.ntw.Ok ((nchEmbOf D hLL0 hc).twI w) 1)
          (algebraMap (D.ntw.O0 ((nchEmbOf D hLL0 hc).twI w)) (D.ntw.O ((nchEmbOf D hLL0 hc).twI w)) y)) := by sorry
