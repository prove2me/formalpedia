-- Prove2me | solution 2 for Formalism.L2.KerInert.MMOnb.InC_bE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T18:46:08.184224+00:00
-- url     : https://prove2.me/submissions/b2258c57-31cb-4d88-b745-43579857045c

import Definitions.hex_d5.hex_b1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMOnb
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
import Theorems.hex_46.hex_0d.Thm_Formalism_L2_KerInert_MMOnb_bE_isIntegral
import Theorems.hex_e4.hex_64.Thm_Formalism_L2_KerInert_MMOnb_trace_K_mul
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_e0.hex_d7.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FL_bE_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.MMOnb
variable {D : D7}
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.FrobeniusOrbits
variable (D : D7) (p : ℕ) [hp : Fact p.Prime] {k : ℕ} (e : Fin k → D.host.E)
namespace Formalism.L2.KerInert.MMOnb
theorem _root_.solution {v : D.host.E} (hv : InC D p e v) : InC D p e (D.host.sqd * v) := by
  obtain ⟨⟨t, ht, htv⟩, hvo⟩ := hv
  refine ⟨⟨t, ht, ?_⟩, fun i => ?_⟩
  · have e1 : (t : D.host.E) * (D.host.sqd * v) = D.host.sqd * ((t : D.host.E) * v) := by ring
    rw [e1]
    have := Submodule.smul_mem (AAs D) (⟨D.host.sqd, bE_isIntegral D⟩ : 𝓞 D.host.E) htv
    exact this
  · have e1 : D.host.sqd * v * D.host.conj (e i) =
        (((⟨D.host.sqd, FL.bE_mem D⟩ : D.host.K)) : D.host.E) * (v * D.host.conj (e i)) := by
      show _ = D.host.sqd * _
      ring
    rw [e1, trace_K_mul, hvo i, mul_zero]
end Formalism.L2.KerInert.MMOnb
