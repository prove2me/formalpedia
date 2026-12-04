-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.embAt_frac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T14:04:18.116553+00:00
-- url     : https://prove2.me/submissions/17d92ee3-78e5-48ed-aaf6-6ac6a54c9fdb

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
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (D : D7) (hLL0 : ∀ x : D.what₂.LL, x ∈ D.LL0) (i : D.ntw.Tw) (x : D.LL0) (y z : D.ntw.O0 i)
    (h : D.ntw.emb0 i x * algebraMap (D.ntw.O0 i) (FractionRing (D.ntw.O0 i)) z =
      algebraMap (D.ntw.O0 i) (FractionRing (D.ntw.O0 i)) y) :
    embAt D hLL0 i (x : D.what₂.LL) * algebraMap (D.ntw.Ok i 1) (FractionRing (D.ntw.Ok i 1))
        (algebraMap (D.ntw.O i) (D.ntw.Ok i 1) (algebraMap (D.ntw.O0 i) (D.ntw.O i) z)) =
      algebraMap (D.ntw.Ok i 1) (FractionRing (D.ntw.Ok i 1))
        (algebraMap (D.ntw.O i) (D.ntw.Ok i 1) (algebraMap (D.ntw.O0 i) (D.ntw.O i) y)) := by
  have h2 := congrArg (iotaOk D i 1) h
  rw [map_mul, iotaOk_alg, iotaOk_alg] at h2
  exact h2
end Formalism.MainNotions.Inhab
