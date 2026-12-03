-- Prove2me | Theorems.hex_02.hex_fa.Thm_P2M_Formalism_L2_Col_heckeI_op_apply__0f484be9212a
-- name    : P2M_Formalism_L2_Col_heckeI_op_apply__0f484be9212a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:05:40.750279+00:00
-- url     : https://prove2.me/theorems/02fab09b-2f99-5863-a564-be84eda27b0e
-- title:
--   P2 M Formalism L2 Col hecke I op apply  0f484be9212a: P2 M Formalism L2 Col hecke I op apply  0f484be9212a
-- statement:
--   The P2 M Formalism L2 Col hecke I op apply  0f484be9212a construction uses the P2 M Formalism L2 Col hecke I op apply  0f484be9212a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeInertComm.lean#L285-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeInertComm.lean#L285-L289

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

theorem P2M_Formalism_L2_Col_heckeI_op_apply__0f484be9212a (c : DecoPts S E n ST SG) (P : Ideal (𝓞 E)) (s : List ℕ) (φ : S.EqFun) (d : S.D) :
    (((heckeI c P s).op φ : S.EqFun) : S.D → S.V) d =
      ∑ e ∈ ((c.pts d).inertNb P s).map c.pts.symm.toEmbedding, (φ : S.D → S.V) e := by sorry

alias «Formalism».«L2».«Col».«heckeI_op_apply'» := P2M_Formalism_L2_Col_heckeI_op_apply__0f484be9212a
