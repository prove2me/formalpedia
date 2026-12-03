-- Prove2me | Theorems.hex_41.hex_37.Thm_Formalism_L2_Col_pt_algebraMap
-- name    : Formalism.L2.Col.pt_algebraMap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T06:59:53.961164+00:00
-- url     : https://prove2.me/theorems/413744a4-2c0d-5a8a-a9e3-c67b34403f58
-- title:
--   Col: pt algebra Map
-- statement:
--   The Col construction uses the pt algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L229-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L229-L234

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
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
open Formalism Formalism.L2 Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
variable {O K V I : Type} [CommRing O] [Field K] [Algebra O K]
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V]
variable {op : I → End K V}

theorem Formalism.L2.Col.pt_algebraMap (ψ : hAlg O op →ₐ[O] O) (r : O) (h : algebraMap O (End K V) r ∈ hAlg O op) :
    pt ψ ⟨algebraMap O (End K V) r, h⟩ = algebraMap O K r := by sorry
