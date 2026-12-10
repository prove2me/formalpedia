-- Prove2me | Theorems.hex_46.hex_04.Thm_Formalism_L2_Col_th_adI
-- name    : Formalism.L2.Col.th_adI
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T11:33:34.422088+00:00
-- url     : https://prove2.me/theorems/46044d26-7cad-5707-beda-ec059deb41e4
-- title:
--   Col: th ad I
-- statement:
--   The Col construction uses the th ad I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedMvC.lean#L102-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedMvC.lean#L102-L111

import Definitions.hex_98.hex_b9.Def_Formalism_LocalToGlobal_Columns_TiedMvG
import Definitions.hex_11.hex_bb.Def_Formalism_LocalToGlobal_Columns_TiedMvB
import Definitions.hex_4b.hex_bb.Def_Formalism_LocalToGlobal_Columns_HermOwed
import Definitions.hex_ab.hex_80.Def_Formalism_LocalToGlobal_Columns_TiedMvC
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

theorem Formalism.L2.Col.th_adI (u : d.what₂.Word) (i : ℕ) (hm : i ≤ d.R.m) (v : d.Pr.vT u) (c : StCl (Pr := d.Pr) d.W d.lev u i)
    (d₁ : DecoSet d.X.E (d.R.N i) (d.Pr.vT u) d.Pr.vGs)
    (h : Deco.SameOff (d.Pr.vT u) d.Pr.vGs (tieEV d.sp.cm d.hX d.hPr u v).1 (d.repr u i c).1 d₁.1) :
    Formalism.L2.Herm.AdStep d.sp.cm.sig (d.sp.X i).gram (hermPack hS hP hK u i hm).lev.U ((hermPack hS hP hK u i hm).cls.y c).1
      ((hermPack hS hP hK u i hm).cls.y (clsD (colVal (Pr := d.Pr) d.W u i (d.Pr.vT u) d.Pr.vGs) (d.lev i) d₁)).1
      (Formalism.L2.Forms.reGL (d.sp.X_rank i hm).symm _ (ufGL d.X.E (d.R.N i) (tamMv (Pr := d.Pr) d.W d.lev u i d₁)))
      (tieEV d.sp.cm d.hX d.hPr u v).1 := by sorry
