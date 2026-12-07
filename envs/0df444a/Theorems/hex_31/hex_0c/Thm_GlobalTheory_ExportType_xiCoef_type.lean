-- Prove2me | Theorems.hex_31.hex_0c.Thm_GlobalTheory_ExportType_xiCoef_type
-- name    : GlobalTheory.ExportType.xiCoef_type
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:57:27.719924+00:00
-- url     : https://prove2.me/theorems/310c2d22-8ce0-577f-b6a2-6e3766f34436
-- title:
--   Export Type: xi Coef type
-- statement:
--   The Export Type construction uses the xi Coef type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemLevelTypeFormsOfUniversalCoeffReading.lean#L181-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemLevelTypeFormsOfUniversalCoeffReading.lean#L181-L203

import Mathlib
import Definitions.hex_be.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleIndexBoundAllPowers
import Definitions.hex_e7.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIsScalar
import Definitions.hex_74.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualTypePlacesIsSplitNonconjugateOfAdmissible
import Definitions.hex_cd.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChosenPlacesAdmissibleGoodSetup
import Definitions.hex_49.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistingCharacterAdmissibleGaloisTwistGood
import Definitions.hex_36.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjPlNeOfSplit
import Definitions.hex_c9.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemBlockTriangularTwoBlockSizesOfLe
import Definitions.hex_72.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteGroupLiftsToParahoricLevel
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_1b.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemLevelTypeFormsOfUniversalCoeffReading
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Links (PolF Vc Wc)
open Formalism.L2.NTheta (IsIdemAt)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.ExportType
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ExportSeries GlobalTheory.ExportSeries.DualType
variable {D : D7} {S T : HSp D}
variable {B : Base S T}

theorem GlobalTheory.ExportType.xiCoef_type {C : Type} [AddCommGroup C] [Fintype C] (hB : B.Good) (hS : S.SigOK) {u : UnivTwist D C}
    {Q : Finset (Pl D.host.E)} (hu : u.Good Q) (hQ : B.admitted Q)
    {Φ : ∀ PP : Pl D.host.E, C → Matrix (Fin T.rank) (Fin S.rank) (kP PP) → ℚ} (hΦ : Base.IsAdmFam u Q Φ)
    {ω : PairRep S T} (hω : B.IsWeil 1 ω) {a : G0 B.G.Pg T.rank} (hH : a ∈ B.G.P.H) {κ : GA D T} (hκ : Lifts B a κ)
    (h : GA D S) (P : PolF D T.rank S.rank) (c : ↥Q → C) (g : GA D T) :
    B.xiCoef ω u Q Φ h P c (g * κ) = ((B.G.P.chi ⟨a, hH⟩ : ℂˣ) : ℂ) * B.xiCoef ω u Q Φ h P c g := by sorry
