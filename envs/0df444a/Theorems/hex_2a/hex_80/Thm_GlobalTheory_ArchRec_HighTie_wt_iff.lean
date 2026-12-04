-- Prove2me | Theorems.hex_2a.hex_80.Thm_GlobalTheory_ArchRec_HighTie_wt_iff
-- name    : GlobalTheory.ArchRec.HighTie.wt_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T19:23:04.076588+00:00
-- url     : https://prove2.me/theorems/2a807fdf-2d34-565c-a89e-2136f7048718
-- title:
--   High Tie: wt iff
-- statement:
--   The High Tie construction uses the wt iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DiscreteSeriesModelIsometryUnitHighestVectorIff.lean#L151-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DiscreteSeriesModelIsometryUnitHighestVectorIff.lean#L151-L182

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_4d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DoubleCoverUpqKsetGeneratedByExp
import Definitions.hex_32.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtremalLowestKtypeKilledByCompactRoots
import Definitions.hex_b5.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesModelIsometryUnitHighestVectorIff
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
open Formalism.IndefR.Mult (DSModel dualPar parA parB)
open Formalism.MainNotions.SchurIrreducible (AdmGK ARi ARiiiUp ARiiiDown ARiiiLine DiscreteSeriesBlattner admQ5)
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction hiding Mat
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix (SignCompat plainMat barMat)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (fockIp)
open GlobalTheory.Chain (signed)
open GlobalTheory.Chain.RealIt (LPol locS locT IsPolyIso)
open MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ArchRec
noncomputable section
open GlobalTheory GlobalTheory.ArchRec GlobalTheory.ArchRec.HighTie
open GlobalTheory.RealPar.TorusWt GlobalTheory.RealPar.KStabLie GlobalTheory.CoverKGen
variable {p q n : ℕ} {T : GrpData p q}
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} {M : DSModel V S} {τ : D.what₂.Tau} {R : DSRep T}
  {br cj : Bool} {e : Ix p q ≃ Fin V.rank} {m : ℤ} {U : M.H τ → R.U.H}

theorem GlobalTheory.ArchRec.HighTie.wt_iff (h : Comparison₂ R M τ br cj e m U) {c : ℚ} (hm : (m : ℚ) = 2 * c) {μ : Fin V.rank → ℝ} {ν : Ix p q → ℝ}
    (hν : ∀ a, μ (e a) = sg br cj * (ν a + c)) {y : M.H τ} {w : R.HK.V} (hy : U y = R.ι w) :
    IsWtOn (Formalism.REAL.Kset (M.ε τ)) (M.σ τ) μ y ↔ ∀ a, R.HK.act (Eab a a) w = ((ν a : ℝ) : ℂ) • w := by sorry
