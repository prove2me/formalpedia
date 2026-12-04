-- Prove2me | Theorems.hex_28.hex_2c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HookProductDictionary_hookProduct_pos
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.HookProductDictionary.hookProduct_pos
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:28:41.052039+00:00
-- url     : https://prove2.me/theorems/282cc319-8619-54c1-a027-e69b923d4d6f
-- title:
--   Hook Product Dictionary: hook Product pos
-- statement:
--   The Hook Product Dictionary construction uses the hook Product pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/HookProductDictionary.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/HookProductDictionary.lean#L20-L23

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_cc.hex_14.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HookProductDictionary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HookProductDictionary
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
  Formalism.IndefR.FWT Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.IndefiniteRowSideFullHecke.HookProductDictionary.hookProduct_pos (n : ℕ) (a : ℕ → ℕ) : 0 < hookProduct n a := by sorry
