-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT.psi_sum_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T07:49:25.974425+00:00
-- url     : https://prove2.me/submissions/c11b0606-9bbd-4d69-8911-737d0bb64fa5

import Definitions.hex_7f.hex_63.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTEmb
import Definitions.hex_f9.hex_b5.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTNorm
import Definitions.hex_4d.hex_95.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTGeo
import Definitions.hex_c5.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTLat
import Theorems.hex_3b.hex_28.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_LT_psi_rat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Module
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT
theorem _root_.solution {S : HSpace E} (M : Model S) (L : Submodule (𝓞 E) S.V) {ι : Type} [Fintype ι]
    (e : Basis ι ℤ L) (c : ι → ℚ) :
    psi M (∑ i, (c i : E) • (e i : S.V)) = ∑ i, (c i : ℝ) • psi M (e i : S.V) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ psi_rat M (c i) _
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT
