-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.ne_of_T_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T13:44:27.257001+00:00
-- url     : https://prove2.me/submissions/ee3f55c9-7304-4783-8ea7-31ceb3913609

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Theorems.hex_f8.hex_d5.Thm_Formalism_L2_Col_T_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Matrix
variable {X : Fields} {Pr : Primes X} {R : Ranks}
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
  (Tp : TopLev X Pr R (QE sel (mu : Chr X.F X.E X.K)))
namespace GlobalTheory.Mem.Col2
theorem _root_.solution (hPr : Pr.Ok) (u : Pr.Word) (P : Pr.vT u) {w : HeightOneSpectrum (𝓞 X.E)}
    (h : (Pr.T u : 𝓞 X.E) ∉ w.asIdeal) : w ≠ P.1 ∧ w ≠ conjPrime₂ P.1 :=
  ⟨fun e => h (by rw [e]; exact T_mem hPr u P), fun e => h (by rw [e, mem_conjP, map_natCast]; exact T_mem hPr u P)⟩
end GlobalTheory.Mem.Col2
