-- Prove2me | solution 1 for GlobalTheory.PrimeToInertia.continuous_Tdual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:41:04.354694+00:00
-- url     : https://prove2.me/submissions/2c1d6d6e-a876-436f-8224-7cc8ea74c8b7

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_4f.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCohomologyVanishesOfPrimeToLNormalNoInStatement
import Definitions.hex_d4.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAlgebraMapPadicInt
import Theorems.hex_73.hex_4e.Thm_GlobalTheory_PrimeToInertia_continuous_algebraMap_padicInt
import Theorems.hex_17.hex_ef.Thm_GlobalTheory_PrimeToInertia_l_mem
import Theorems.hex_4d.hex_02.Thm_GlobalTheory_PrimeToInertia_continuous_Tmat
import Theorems.hex_01.hex_b2.Thm_GlobalTheory_PrimeToInertia_Tmat_inv
import Theorems.hex_74.hex_03.Thm_ReciprocityTheory_Gal_continuous_cycZ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.PrimeToInertia
open GlobalTheory.TameInertiaGen
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
namespace GlobalTheory.PrimeToInertia
theorem _root_.solution (i : X.Tw) (s : X.Sig i) : Continuous (Tdual i s) := by
  have h1 : Continuous fun g : GE N => ((eps0 X i g : (X.O0 i)ˣ) : X.O0 i) :=
    (continuous_algebraMap_padicInt _ (X.twistBaseCoefficientRing_isAdic i) (l_mem i)).comp
      (Units.continuous_val.comp (continuous_cycZ D.host.E N.Om (X.l i)))
  have h2 : Continuous fun g : GE N => (Tmat i s g)⁻¹.transpose := by
    simp_rw [Tmat_inv]
    exact ((continuous_Tmat i s).comp continuous_inv).matrix_transpose
  exact h1.smul h2
end GlobalTheory.PrimeToInertia
