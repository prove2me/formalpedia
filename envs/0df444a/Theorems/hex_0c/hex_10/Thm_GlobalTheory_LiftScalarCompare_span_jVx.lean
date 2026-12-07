-- Prove2me | Theorems.hex_0c.hex_10.Thm_GlobalTheory_LiftScalarCompare_span_jVx
-- name    : GlobalTheory.LiftScalarCompare.span_jVx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:43:37.584489+00:00
-- url     : https://prove2.me/theorems/0c108d8f-aed0-5e33-9caf-0f48a0be7cbb
-- title:
--   Lift Scalar Compare: span j Vx
-- statement:
--   The Lift Scalar Compare construction uses the span j Vx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodScalarOfIsAdelicScalar.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodScalarOfIsAdelicScalar.lean#L23-L29

import Mathlib
import Definitions.hex_fd.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefInjective
import Definitions.hex_ed.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodScalarOfIsAdelicScalar
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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
open scoped TensorProduct InnerProductSpace
open GlobalTheory GlobalTheory.LiftScalarCompare
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
  Formalism.IndefR.FWT Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {i : Fin D.R.m}

theorem GlobalTheory.LiftScalarCompare.span_jVx (hV : R.models_HV) (hj : R.models_jV) : Submodule.span ℂ (Set.range (jVx R i A.μ0)) = ⊤ := by sorry
