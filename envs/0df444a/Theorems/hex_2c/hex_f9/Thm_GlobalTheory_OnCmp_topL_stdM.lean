-- Prove2me | Theorems.hex_2c.hex_f9.Thm_GlobalTheory_OnCmp_topL_stdM
-- name    : GlobalTheory.OnCmp.topL_stdM
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:32:18.5367+00:00
-- url     : https://prove2.me/theorems/2cf9f3eb-604b-5046-a8e4-b76ac3bf1d1b
-- title:
--   On Cmp: top L std M
-- statement:
--   The On Cmp construction uses the top L std M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ReadsOnlyOmegaFree.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ReadsOnlyOmegaFree.lean#L23-L26

import Mathlib
import Definitions.hex_b2.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KerDatTuple
import Definitions.hex_b8.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReadsOnlyOmegaFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OnCmp
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.IndefR.Datum Formalism.IndefR.Lev
open GlobalTheory.FormTies GlobalTheory.OnTies GlobalTheory.TraceClassRank
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (i : Fin D.R.m)
open Classical

theorem GlobalTheory.OnCmp.topL_stdM {κ : Type} [Zero κ] [One κ] {b a : ℕ} (h : a ≤ b) : topL a (stdM κ b a) = 1 := by sorry
