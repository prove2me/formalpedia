-- Prove2me | Theorems.hex_2e.hex_55.Thm_Formalism_L2_Col_range_blockProjC
-- name    : Formalism.L2.Col.range_blockProjC
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T07:00:04.090779+00:00
-- url     : https://prove2.me/theorems/2e55d2b8-90b6-53df-afa3-8f5f605eb45d
-- title:
--   Col: range block Proj C
-- statement:
--   The Col construction uses the range block Proj C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L1274-L1278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L1274-L1278

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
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
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))} {S : GSD K}

theorem Formalism.L2.Col.range_blockProjC [FiniteDimensional K S.EqFun] (c : DecoPts S E n ST SG)
    (S0 : Set (HeightOneSpectrum (𝓞 E))) (hc : HeckeComm c S0) (hs : HeckeFieldsIn c S0) (t : ℕ)
    (bl : List (LevOff ST SG S0 → K)) (hb : BlockOk t bl) :
    LinearMap.range (blockProjC c S0 hc hs t bl hb) = blockSumC c S0 t bl hb := by sorry
