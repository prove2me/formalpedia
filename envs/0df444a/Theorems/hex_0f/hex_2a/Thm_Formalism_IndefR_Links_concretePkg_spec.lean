-- Prove2me | Theorems.hex_0f.hex_2a.Thm_Formalism_IndefR_Links_concretePkg_spec
-- name    : Formalism.IndefR.Links.concretePkg_spec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T12:21:40.87491+00:00
-- url     : https://prove2.me/theorems/0f2acdfa-2fd0-5622-853b-6a7f54573851
-- title:
--   Links: concrete Pkg spec
-- statement:
--   The Links construction uses the concrete Pkg spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/ConcretePkgSpec.lean#L218-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/ConcretePkgSpec.lean#L218-L223

import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]

theorem Formalism.IndefR.Links.concretePkg_spec {s : ℕ} (hOk : A.fam.Ok s) (hsep : A.fam.TypesSep) (R : RealDat D A Ks) (F : Face D A)
    (Y : RealDat.RealCol R F) (C CH : ℝ) (hC : R.Char F) (hY : Y.Char) (hL : ConcreteLinks R F Y C CH) :
    (concretePkg hOk hsep R F Y C CH hC hY hL).Zs = (R.toCx F).zs ∧
      (concretePkg hOk hsep R F Y C CH hC hY hL).core.base.toIndefData = (R.toCx F).data F.cr false ∧
      (concretePkg hOk hsep R F Y C CH hC hY hL).core.cols.toIndefData = (R.toCx F).data F.cr true ∧
      (concretePkg hOk hsep R F Y C CH hC hY hL).core.base.μ = R.mu := by sorry
