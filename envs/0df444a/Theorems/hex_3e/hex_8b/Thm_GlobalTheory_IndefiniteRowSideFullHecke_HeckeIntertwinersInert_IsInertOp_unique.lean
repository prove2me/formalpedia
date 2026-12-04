-- Prove2me | Theorems.hex_3e.hex_8b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HeckeIntertwinersInert_IsInertOp_unique
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.HeckeIntertwinersInert.IsInertOp.unique
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:48:32.210501+00:00
-- url     : https://prove2.me/theorems/3e8b94b0-ee8b-5f9e-a7a0-f28914618042
-- title:
--   Is Inert Op: unique
-- statement:
--   The Is Inert Op construction uses the unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/HeckeIntertwinersInert.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/HeckeIntertwinersInert.lean#L41-L43

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_89.hex_ec.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_HeckeIntertwinersInert
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField
open Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HeckeIntertwinersInert
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]

theorem GlobalTheory.IndefiniteRowSideFullHecke.HeckeIntertwinersInert.IsInertOp.unique {R : RealDat D A Ks} {F : Face D A} (hC : R.Char F) {t : T} {i : InertIx R t}
    {U U' : Module.End ℂ (R.HX t).H} (h : IsInertOp R t i U) (h' : IsInertOp R t i U') : U = U' := by sorry
