-- Prove2me | solution 1 for Formalism.L2.Ker.stepHyp_of_la
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:12:04.3295+00:00
-- url     : https://prove2.me/submissions/3b7641cf-5117-45ab-9f2d-55bbae019bdc

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Theorems.hex_1f.hex_6a.Thm_Formalism_L2_Ker_indTieD_of_la
import Theorems.hex_d8.hex_25.Thm_Formalism_L2_Ker_indAdd_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
namespace Formalism.L2.Ker
theorem _root_.solution {X : Fields} (A : Amb X) (a b : ℕ) (Sall : Finset (HeightOneSpectrum (𝓞 X.E))) (D : ℕ) (hD : 0 < D)
    (h : A.LaHyp a b Sall) (hfin : LatFin (X := X) a b Sall) (hsm : A.ESmooth a b) (hrat : A.JetsRat a b Sall D) : A.StepHyp a b Sall D := by
  unfold Amb.StepHyp
  exact ⟨hfin, indAdd_of A a b Sall D hD hfin (indTieD_of_la A a b Sall D hD h), hsm, hrat⟩
end Formalism.L2.Ker
