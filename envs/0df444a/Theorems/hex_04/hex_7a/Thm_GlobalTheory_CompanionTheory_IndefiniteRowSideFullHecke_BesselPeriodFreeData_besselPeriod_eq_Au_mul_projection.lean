-- Prove2me | Theorems.hex_04.hex_7a.Thm_GlobalTheory_CompanionTheory_IndefiniteRowSideFullHecke_BesselPeriodFreeData_besselPeriod_eq_Au_mul_projection
-- name    : GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.BesselPeriodFreeData.besselPeriod_eq_Au_mul_projection
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:19:28.350319+00:00
-- url     : https://prove2.me/theorems/047aba3e-5438-5e74-adaa-6ee52eac6b06
-- title:
--   Bessel Period Free Data: bessel Period eq Au mul projection
-- statement:
--   The Bessel Period Free Data construction uses the bessel Period eq Au mul projection property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/ParallelStatements/FiniteSums/BesselPeriodFreeData.lean#L305-L310
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/ParallelStatements/FiniteSums/BesselPeriodFreeData.lean#L305-L310

import Mathlib
import Definitions.hex_72.hex_70.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_UnfDefs
import Definitions.hex_78.hex_cd.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_BesPerSt
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_aa.hex_3c.Def_Development_AutomorphicSpectrum_ParallelStatements_FiniteSums_BesselPeriodFreeData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Eqv Formalism.IndefR.Mi
  Formalism.IndefR.Mult MeasureTheory Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.BesselPeriodFreeData
variable {D : D7}
variable {u : D.what₂.Word}
variable {R : RealData D u} (a : RealVec R → (∀ j, Ginf D j) → ℂ) (p : ∀ fd : FreeData R, (∀ j, GfC (fd.Y j)) → ℂ)

theorem GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.BesselPeriodFreeData.besselPeriod_eq_Au_mul_projection (h2 : PartII a p) (h3 : PartIII p) (fd : FreeData R) (hfd : fd.OK) (da : RealVec R) :
    fd.IsBesselPeriod da (Au a p da * Pj p fd 0 1) := by sorry
