-- Prove2me | solution 1 for GlobalTheory.LagWitt.hyperbolic_fromCols
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T01:23:40.36473+00:00
-- url     : https://prove2.me/submissions/6029a863-2bd7-416f-a315-4b676d676a66

import Mathlib
import Definitions.hex_b3.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameOfFst
import Definitions.hex_25.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRationalUnitaryDoubledLagrangianFrameWitt
import Theorems.hex_30.hex_48.Thm_GlobalTheory_LagWitt_cT_fromCols
import Theorems.hex_0d.hex_17.Thm_GlobalTheory_LagWitt_cT_form

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open GlobalTheory.RawLift GlobalTheory.SWLagTerms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LagWitt
open Matrix Formalism.UG
variable {K : Type} [Field K] (σ : K →+* K)
namespace GlobalTheory.LagWitt
theorem _root_.solution (hσ : ∀ x, σ (σ x) = x) {ι : Type} [Fintype ι] [DecidableEq ι]
    (J : Matrix (ι ⊕ ι) (ι ⊕ ι) K) (hJ : cT σ J = J) (Z Z' : Matrix (ι ⊕ ι) ι K) (h : cT σ Z * J * Z = 0)
    (a : cT σ Z * J * Z' = 1) (b : cT σ Z' * J * Z' = 0) :
    cT σ (fromCols Z Z') * J * fromCols Z Z' = fromBlocks 0 1 1 0 := by
  have c : cT σ Z' * J * Z = 1 := by rw [← cT_form σ hσ J hJ, a, _root_.Formalism.UG.cT_one]
  rw [cT_fromCols, fromRows_mul, fromRows_mul_fromCols, h, a, b, c]
end GlobalTheory.LagWitt
