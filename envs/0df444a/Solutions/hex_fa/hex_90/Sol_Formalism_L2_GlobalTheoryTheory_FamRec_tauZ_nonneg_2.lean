-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.FamRec.tauZ_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T21:23:16.293805+00:00
-- url     : https://prove2.me/submissions/4d887217-51bb-4d9c-95f2-5b270e516d73

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_2e.hex_f8.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_tauZ_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D)
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution (hτ : TauNat L) (z : slopeLatticeData.FinPl D.what₂.LL) : 0 ≤ tauZ L z := by
  obtain ⟨n, hn⟩ := hτ (plB D z)
  rw [tauZ_apply, hn]
  apply Int.floor_nonneg.2
  unfold DV.ur
  positivity
end Formalism.L2.GlobalTheoryTheory.FamRec
