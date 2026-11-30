-- Prove2me | Theorems.hex_1a.hex_ee.Thm_Formalism_L2_Host_delta_side
-- name    : Formalism.L2.Host.delta_side
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:21:56.749864+00:00
-- url     : https://prove2.me/theorems/1aee13be-4816-55fa-b168-7ef13244102e
-- title:
--   Host: delta side
-- statement:
--   The Host construction uses the delta side property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharGal.lean#L38-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharGal.lean#L38-L53

import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_bc.hex_e0.Def_Formalism_LocalToGlobal_UnitaryNorms_CharGal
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
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.ConjugateSelfDual ReciprocityTheory.Gal

theorem Formalism.L2.Host.delta_side (D : D7) (a : D.nd.Loc) (σ : Formalism.ConjugateSelfDual.G D.host.E D.nd.Om) (x x' : D.LL0)
    (hx' : (x' : D.what₂.LL) = star (x : D.what₂.LL))
    (h : algebraMap (D.ntw.O0 (D.ntw.twOf a)) (FractionRing (D.ntw.O0 (D.ntw.twOf a)))
      ((D.ntw.delta (D.ntw.twOf a) σ : (D.ntw.O0 (D.ntw.twOf a))ˣ) : D.ntw.O0 (D.ntw.twOf a)) = D.ntw.emb0 (D.ntw.twOf a) x) :
    toC D a (D.ntw.twist₂ a ((D.ntw.delta (D.ntw.twOf a) σ : (D.ntw.O0 (D.ntw.twOf a))ˣ) : D.ntw.O0 (D.ntw.twOf a))) =
      if D.ntw.twSide a then D.what₂.embLL (x : D.what₂.LL) else D.what₂.embLL (x' : D.what₂.LL) := by sorry
