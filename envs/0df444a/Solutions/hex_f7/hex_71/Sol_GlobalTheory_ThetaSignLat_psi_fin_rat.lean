-- Prove2me | solution 1 for GlobalTheory.ThetaSignLat.psi_fin_rat
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:27:45.679617+00:00
-- url     : https://prove2.me/submissions/fa5512b3-d0e5-4817-97be-1713c9548871

import Mathlib
import Definitions.hex_7f.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHermitianFormScaledCoordinateEq
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_bd.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsSemicharacterCompletedSelfDualLattice
import Definitions.hex_76.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalPointFinitePartIsotropicPairing
import Definitions.hex_1c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSelfDualLatticeSemicharacterVacuumStatement
import Definitions.hex_14.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StdCharFiniteAdeleRationalEqExpTraceStatement
import Definitions.hex_b4.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTraceEqAddStarStatement
import Definitions.hex_5e.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalHomHermitianTraceFormSelfEqFrameNormSumStatement
import Definitions.hex_b2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePointSignEqThetaLawSemicharacter
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_87.hex_6a.Thm_GlobalTheory_PsiFinRat_psi_pairA_zero_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ThetaSignLat
variable {D : D7}

theorem solution : ∀ {D : D7} (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → ∀ q : D.host.F, ψ (pairA D.host.F 0 (algebraMap D.host.F (Af D.host.F) q)) = Complex.exp (2 * Real.pi * Complex.I * ∑ τ, tauE D τ (q : D.host.E)) := by
  exact GlobalTheory.PsiFinRat.psi_pairA_zero_algebraMap
