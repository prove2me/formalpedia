-- Prove2me | Theorems.hex_43.hex_f3.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ThetaPrimeMultiplicity_isThetaPrimeMult_thF_iff
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ThetaPrimeMultiplicity.isThetaPrimeMult_thF_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:17:10.248762+00:00
-- url     : https://prove2.me/theorems/43f3f7ae-2890-57f9-a124-9faf4ae96fae
-- title:
--   Theta Prime Multiplicity: is Theta Prime Mult th F iff
-- statement:
--   The Theta Prime Multiplicity construction uses the is Theta Prime Mult th F iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/ThetaPrimeMultiplicity.lean#L51-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/ThetaPrimeMultiplicity.lean#L51-L53

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_42.hex_f2.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaPrimeMultiplicity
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
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ThetaPrimeMultiplicity
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]

theorem GlobalTheory.IndefiniteRowSideFullHecke.ThetaPrimeMultiplicity.isThetaPrimeMult_thF_iff (R : RealDat D A Ks) :
    (∀ i t, IsThetaPrimeMult R i t (R.thF i t)) ↔ R.thP_thF_mem ∧ R.thP_thF := by sorry
