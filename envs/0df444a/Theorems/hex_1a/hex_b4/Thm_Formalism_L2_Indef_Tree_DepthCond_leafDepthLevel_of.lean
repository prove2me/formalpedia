-- Prove2me | Theorems.hex_1a.hex_b4.Thm_Formalism_L2_Indef_Tree_DepthCond_leafDepthLevel_of
-- name    : Formalism.L2.Indef.Tree.DepthCond.leafDepthLevel_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T19:11:13.286423+00:00
-- url     : https://prove2.me/theorems/1ab466e8-5ae1-52bb-9742-b91fcac5329f
-- title:
--   Depth Cond: leaf Depth Level of
-- statement:
--   The Depth Cond construction uses the leaf Depth Level of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/DepthCond.lean#L141-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/DepthCond.lean#L141-L196

import Mathlib
import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_d4.hex_eb.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthCond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.Indef.Tree.DepthCond
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.DIV Formalism.BasicNotions
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {Bs : DefBase K} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {c : OnConst}

theorem Formalism.L2.Indef.Tree.DepthCond.leafDepthLevel_of (N : IndefNum Bs) (O : OnObj S P c) (Nd : NumDatum) (ι : Bs.J → ℕ) (TO : ℕ)
    (e₁ e₂ : HeightOneSpectrum (𝓞 K) → ℕ) (ν : HeightOneSpectrum (𝓞 K) → Bs.J → ℝ) (DL Dk : Bs.J → ℝ)
    (cR : RoundCore) (cN : NuLevelCore) (cL : LevelCore) (cF : FjPCore)
    (hPg : LeafPage O) (tT : TieT O TO) (hT : 1 ≤ TO) (tE : TieE O e₁ e₂ ν) (tF : ContentEqualsDatumContent N Nd ι) (tP : TiePrimes O Nd)
    (iν : NuLevel O ν DL) (iD : DegScale O DL Dk) (iP : DegLevelPage O Dk) (iR : RamLevel O e₂) (iS : SigmaLevel O)
    (iN : NnLevel O Nd ι) :
    LeafDepthLevel N O := by sorry
