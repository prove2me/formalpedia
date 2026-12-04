-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.jetsInt_der
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:21:09.065379+00:00
-- url     : https://prove2.me/submissions/a1acd1a7-b598-4695-9d91-38d7f38289f9

import Mathlib
import Definitions.hex_23.hex_2a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IntegralityIffAwayAtD
import Definitions.hex_0b.hex_55.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DlAppendSingle
import Theorems.hex_fc.hex_1e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_Dl_append_single
import Theorems.hex_d2.hex_30.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_jetsInt_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
variable {D : D7} {N N' : ℕ} {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
local notation "Ser" => MvPowerSeries (D.what₂.Tau × Fin N' × Fin N) ℂ_[p]
variable {lam}
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
theorem _root_.solution {Y : Submodule (𝓞 D.host.E) (Matrix (Fin N') (Fin N) D.host.E)} {F : Ser}
    (hF : JetsInt D lam Y F) {a : Matrix (Fin N') (Fin N) D.host.E} (ha : a ∈ Y) :
    JetsInt D lam Y (der D lam a F) := by
  rw [jetsInt_iff] at hF ⊢
  intro l hl
  rw [← Dl_append_single]
  refine hF _ (fun y hy => ?_)
  rcases List.mem_append.1 hy with h | h
  · exact hl y h
  · rw [List.mem_singleton.1 h]
    exact ha
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
