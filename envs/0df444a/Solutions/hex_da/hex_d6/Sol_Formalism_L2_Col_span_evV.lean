-- Prove2me | solution 1 for Formalism.L2.Col.span_evV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T09:28:49.780152+00:00
-- url     : https://prove2.me/submissions/c7e9f8db-b1de-4cde-9a57-3173e85f2a10

import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_2d.hex_1c.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDlatLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Theorems.hex_f5.hex_eb.Thm_Formalism_L2_Col_CSpan_le_span
import Theorems.hex_5f.hex_e1.Thm_Formalism_L2_Col_evV_mem_ValC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Forms Matrix MvPolynomial Formalism.L2.DIV
open Formalism.REAL (fockF)
open Formalism.GradedWeylDivisibility (blockAct)
open scoped ComplexOrder Pointwise
variable {E K : Type} [Field E] [Field K] {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (emb : ι → E →+* K) (J : Matrix (Fin n) (Fin n) E) (lam : ι → DomWeight n) (s : K →+* ℂ) :
    Submodule.span ℂ (Set.range (evV emb J lam s)) = ValC (gramC J (embAt s emb)) lam := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨F, rfl⟩
    exact evV_mem_ValC emb J lam s F
  · unfold ValC
    refine (Submodule.map_mono (CSpan_le_span s lam)).trans ?_
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨P, ⟨Q, hQ, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨⟨Q, hQ⟩, rfl⟩
end Formalism.L2.Col
