-- Prove2me | solution 1 for GlobalTheory.NormSum.VacInt.intG_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:53:00.935739+00:00
-- url     : https://prove2.me/submissions/f76e44b0-0bc7-4a48-bd1b-21ed44b73124

import Mathlib
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_3b.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsDual
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_01.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseOneAddPreservingAdelicCompletion
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_08.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Hilbert90IntegralIdelesOfMovedPrimes
import Theorems.hex_2f.hex_fb.Thm_GlobalTheory_NormSum_VacInt_one_entry_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.VacInt
open Matrix TensorProduct NumberField IsDedekindDomain Formalism.UG Formalism.UG.P
open scoped Pointwise
open Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {a d : ℕ} {e0 : VC D a d → ℂ}
namespace GlobalTheory.NormSum.VacInt
theorem _root_.solution (D : D7) (N : ℕ) : IntG D ((1 : GA D N) : GL (Fin N) (AE D)) := fun i j =>
  ⟨one_entry_mem _ i j, one_entry_mem _ i j⟩
end GlobalTheory.NormSum.VacInt
