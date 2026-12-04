-- Prove2me | Theorems.hex_08.hex_49.Thm_GlobalTheory_RawLift_Laws_isRaw_unique
-- name    : GlobalTheory.RawLift.Laws.isRaw_unique
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T05:52:42.628724+00:00
-- url     : https://prove2.me/theorems/0849d648-39c2-559d-9f6a-730b78b5a528
-- title:
--   Laws: is Raw unique
-- statement:
--   The Laws construction uses the is Raw unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LengthPosOfPosDef.lean#L107-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LengthPosOfPosDef.lean#L107-L109

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_d9.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfChar
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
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
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RawLift
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
set_option maxHeartbeats 1000000

theorem GlobalTheory.RawLift.Laws.isRaw_unique {R : RealDat D A Ks} {F : Face D A} (h : Laws R F) {i : Fin D.R.m} {t : T}
    {th th' : (R.HV i t).H →ₗ[ℂ] (R.HW i (sg0 D A)).H} (h₁ : IsRaw R i t th) (h₂ : IsRaw R i t th') : th = th' := by sorry
