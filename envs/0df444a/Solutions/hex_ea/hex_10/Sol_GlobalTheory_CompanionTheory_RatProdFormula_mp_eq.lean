-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RatProdFormula.mp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:07:17.385949+00:00
-- url     : https://prove2.me/submissions/0e13ddd1-a9cb-442d-96fb-af6598ec577f

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_f2.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductFormulaModulusRational
import Theorems.hex_dc.hex_82.Thm_GroundTheory_Automorphic_GodementSection_modulus_adicCompletion


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RatProdFormula
namespace GlobalTheory.CompanionTheory.RatProdFormula
theorem _root_.solution (α : ℚˣ) (v : Pl) (s : ℂ) :
    mp (Ad3.R.lc v (pri α)) s = ((nf α v : ℝ) : ℂ) ^ s := by
  have h := GroundTheory.Automorphic.GodementSection.modulus_adicCompletion (K := ℚ) v
    (((Ad3.R.lc v (pri α)) : (Qv v)ˣ) : Qv v)
  have h2 : ‖(((Ad3.R.lc v (pri α)) : (Qv v)ˣ) : Qv v)‖ = nf α v := rfl
  rw [h2] at h
  unfold mp
  rw [h]
end GlobalTheory.CompanionTheory.RatProdFormula
