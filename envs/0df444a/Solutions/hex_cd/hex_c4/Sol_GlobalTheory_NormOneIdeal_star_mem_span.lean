-- Prove2me | solution 1 for GlobalTheory.NormOneIdeal.star_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T21:48:28.001151+00:00
-- url     : https://prove2.me/submissions/8d0d3146-8423-42bd-85e1-f4ccc65c7805

import Mathlib
import Definitions.hex_06.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVSpanSingleton
import Definitions.hex_da.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPowPrincipal
import Theorems.hex_88.hex_4b.Thm_GlobalTheory_NormOneIdeal_star_integer_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions GlobalTheory.CharVal GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation
open GlobalTheory GlobalTheory.NormOneIdeal
namespace GlobalTheory.NormOneIdeal
theorem _root_.solution {E : Type} [Field E] [NumberField E] [StarRing E] (z x : E)
    (hx : x ∈ Submodule.span (𝓞 E) {z}) : star x ∈ Submodule.span (𝓞 E) {star z} := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
  obtain ⟨b, hb⟩ := star_integer_smul a
  refine Submodule.mem_span_singleton.2 ⟨b, ?_⟩
  rw [Algebra.smul_def, Algebra.smul_def, star_mul']
  exact congrArg (· * star z) hb
end GlobalTheory.NormOneIdeal
