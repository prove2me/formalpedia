-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Nil.Asm.pullH_supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:08:08.394225+00:00
-- url     : https://prove2.me/submissions/798f9feb-2411-40f1-b7fd-bfde6647a786

import Definitions.hex_5c.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_TranslInv
import Definitions.hex_73.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_BezoutHypotheses_Bez2
import Definitions.hex_6c.hex_b6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_NilpotentHypotheses_ContinuousLin
import Definitions.hex_7c.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_BezoutHypotheses_ContinuousHom
import Theorems.hex_a5.hex_07.Thm_PositivityTheory_RgUd_TP_Nil_Asm_comp_hom_mem
import Theorems.hex_c1.hex_dd.Thm_PositivityTheory_RgUd_TP_Nil_Asm_pullH_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Asm
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace PositivityTheory.RgUd.TP.Nil.Asm
theorem _root_.solution {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)} (t : kˣ) (ξ : (Sp k n → ℂ) →ₗ[ℂ] ℂ)
    (h : Supp ξ (Bz Z ×ˢ Set.univ)) : Supp (pullH t ξ) (Bz Z ×ˢ Set.univ) := by
  intro f hf h0
  rw [pullH_apply]
  refine h _ ⟨comp_hom_mem t hf.1, Set.subset_univ _⟩ ?_
  rintro ⟨x, v⟩ ⟨hx, -⟩
  show f (hom t (x, v)) = 0
  apply h0
  refine ⟨?_, Set.mem_univ _⟩
  intro a ha
  show a * ((t : k) • x) = ((t : k) • x) * a
  rw [mul_smul_comm, smul_mul_assoc, hx a ha]
end PositivityTheory.RgUd.TP.Nil.Asm
