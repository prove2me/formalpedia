-- Prove2me | Theorems.hex_37.hex_84.Thm_Formalism_L2_Col_adjacency_level_zero_tied
-- name    : Formalism.L2.Col.adjacency_level_zero_tied
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T11:30:16.723543+00:00
-- url     : https://prove2.me/theorems/3784bd42-a11c-5a29-9d7f-50ef4a7129f9
-- title:
--   Col: adjacency level zero tied
-- statement:
--   The Col construction uses the adjacency level zero tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedMvC.lean#L113-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedMvC.lean#L113-L122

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

theorem Formalism.L2.Col.adjacency_level_zero_tied (u : d.what₂.Word) (v : d.Pr.vT u) (c : StCl (Pr := d.Pr) d.W d.lev u 0)
    (d₁ : DecoSet d.X.E (d.R.N 0) (d.Pr.vT u) d.Pr.vGs)
    (h : Deco.SameOff (d.Pr.vT u) d.Pr.vGs (tieEV d.sp.cm d.hX d.hPr u v).1 (d.repr u 0 c).1 d₁.1) :
    Formalism.L2.Herm.AdStep d.sp.cm.sig d.sp.gram0 (hermPack0 hS hP hK u).lev.U ((hermPack0 hS hP hK u).cls.y c).1
      ((hermPack0 hS hP hK u).cls.y (clsD (colVal (Pr := d.Pr) d.W u 0 (d.Pr.vT u) d.Pr.vGs) (d.lev 0) d₁)).1
      (Formalism.L2.Forms.reGL (Formalism.L2.Forms.rank_eq_first_level d.R).symm _ (ufGL d.X.E (d.R.N 0) (tamMv (Pr := d.Pr) d.W d.lev u 0 d₁)))
      (tieEV d.sp.cm d.hX d.hPr u v).1 := by sorry
