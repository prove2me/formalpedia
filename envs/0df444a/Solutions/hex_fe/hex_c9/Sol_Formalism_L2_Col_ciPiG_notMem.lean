-- Prove2me | solution 1 for Formalism.L2.Col.ciPiG_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:31:03.812877+00:00
-- url     : https://prove2.me/submissions/9df6abe3-8e85-4cf1-9fa1-1875c9486fa5

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Theorems.hex_2f.hex_e2.Thm_Formalism_L2_Col_ciConjPiG_ne_zero
import Theorems.hex_e2.hex_97.Thm_Formalism_L2_Col_mem_divs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X}
namespace Formalism.L2.Col
theorem _root_.solution (hPr : Pr.Ok) (i : Fin 2) {w : HeightOneSpectrum (𝓞 X.E)} (hw : w ∈ Pr.vG i) :
    Pr.piG i ∉ w.asIdeal := by
  intro h
  have hc : X.conjO (Pr.piG i) ∈ w.asIdeal := (mem_divs (ciConjPiG_ne_zero hPr i) w).1 hw
  obtain ⟨a, b, hab⟩ := hPr.piG_cop i
  have h1 : (1 : 𝓞 X.E) ∈ w.asIdeal := by
    rw [← hab]
    exact add_mem (w.asIdeal.mul_mem_left _ h) (w.asIdeal.mul_mem_left _ hc)
  exact one_notMem w h1
end Formalism.L2.Col
