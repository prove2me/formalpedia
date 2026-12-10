-- Prove2me | Theorems.hex_03.hex_d8.Thm_Formalism_L2_Col_th_carI
-- name    : Formalism.L2.Col.th_carI
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T06:11:03.645475+00:00
-- url     : https://prove2.me/theorems/03d84506-a963-5924-b848-7700d04cba26
-- title:
--   Col: th car I
-- statement:
--   The Col construction uses the th car I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CharactersLevelZeroAgree.lean#L66-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CharactersLevelZeroAgree.lean#L66-L73

import Definitions.hex_4b.hex_bb.Def_Formalism_LocalToGlobal_Columns_HermOwed
import Definitions.hex_0f.hex_43.Def_Formalism_LocalToGlobal_Columns_CharactersLevelZeroAgree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {d : ColDat} (a : ColArgs d) (hS : SpStd d.toColBase) (hH : HostHyp d) (hP : PtSurj d) (hK : LocalLevelIsKOneEverywhere d)
  (S : GSplit (Pr := d.Pr) d.sp.cm) (hI : IwAll d S)

theorem Formalism.L2.Col.th_carI (u : d.what₂.Word) (i : ℕ) (h1 : 1 ≤ i) (hm : i ≤ d.R.m) :
    Formalism.L2.Forms.SameCar (CF.rankN (d.colRec a) i hm) ((hermCols a hS hP hK S hI).lev u i h1 hm).Lb (classAgreement a hS hH hP u i hm).lev.Lb
      ((hermCols a hS hP hK S hI).lev u i h1 hm).Uloc (classAgreement a hS hH hP u i hm).lev.Uloc
      ((hermCols a hS hP hK S hI).lev u i h1 hm).U (classAgreement a hS hH hP u i hm).lev.U
      (fun c => (((hermCols a hS hP hK S hI).cls u i h1 hm).y c).1) (fun c => ((classAgreement a hS hH hP u i hm).y c).1)
      (fun c t => (((hermCols a hS hP hK S hI).cls u i h1 hm).stabI c t).1)
      (fun c t => ((classAgreement a hS hH hP u i hm).stabI c t).1) := by sorry
