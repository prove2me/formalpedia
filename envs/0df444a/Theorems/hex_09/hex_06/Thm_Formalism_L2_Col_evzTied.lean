-- Prove2me | Theorems.hex_09.hex_06.Thm_Formalism_L2_Col_evzTied
-- name    : Formalism.L2.Col.evzTied
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T13:09:30.582819+00:00
-- url     : https://prove2.me/theorems/0906511a-deed-54da-9526-9f26f913cbf7
-- title:
--   Col: evz Tied
-- statement:
--   The Col construction uses the evz Tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedXpW.lean#L42-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedXpW.lean#L42-L58

import Definitions.hex_83.hex_aa.Def_Formalism_LocalToGlobal_Columns_TiedXpU
import Definitions.hex_7d.hex_41.Def_Formalism_LocalToGlobal_Columns_TiedXpW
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {d : ColDat} (a : ColArgs d) (hS : SpStd d.toColBase) (hH : HostHyp d) (hP : PtSurjP d) (hQ : PtSurj d)

theorem Formalism.L2.Col.evzTied (u : d.what₂.Word) (hM : TilMove a u)
    (W : CF.ValTied (D := d.colRec a) u (atTTied a hH u).eV d.R.m le_rfl (classAgreement a hS hH hQ u d.R.m le_rfl))
    (hW : ∀ s, (W.eY s).1 = s.1) :
    CF.EvzTie (tilAd a hS hH hP hQ u hM) W (tieEWz a u) := by sorry
