-- Prove2me | Theorems.hex_06.hex_67.Thm_Formalism_L2_Col_hi_commute
-- name    : Formalism.L2.Col.hi_commute
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:57:09.67015+00:00
-- url     : https://prove2.me/theorems/06678f04-48f0-5161-9722-2c0e40fe931e
-- title:
--   Col: hi commute
-- statement:
--   The Col construction uses the hi commute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeInertComm.lean#L242-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeInertComm.lean#L242-L278

import Definitions.hex_63.hex_18.Def_Formalism_LocalToGlobal_Columns_HeckeInertSq
import Definitions.hex_98.hex_f3.Def_Formalism_LocalToGlobal_Columns_PathCountSymmetricHolds
import Definitions.hex_95.hex_1c.Def_Formalism_LocalToGlobal_Columns_HeckeInertComm
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm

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
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module Pointwise
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))} {S : GSD K}
open Classical

theorem Formalism.L2.Col.hi_commute (c : DecoPts S E n ST SG) (A B : LocOp S S)
    (a b : DecoSet E n ST SG → Finset (DecoSet E n ST SG))
    (hA : ∀ (φ : S.EqFun) (d : S.D), ((A.op φ : S.EqFun) : S.D → S.V) d =
      ∑ e ∈ (a (c.pts d)).map c.pts.symm.toEmbedding, (φ : S.D → S.V) e)
    (hB : ∀ (φ : S.EqFun) (d : S.D), ((B.op φ : S.EqFun) : S.D → S.V) d =
      ∑ e ∈ (b (c.pts d)).map c.pts.symm.toEmbedding, (φ : S.D → S.V) e)
    (h : ∀ d f, ((a d).filter fun e => f ∈ b e).card = ((b d).filter fun e => f ∈ a e).card) :
    Commute A.op B.op := by sorry
