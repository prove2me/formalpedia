-- Prove2me | solution 1 for GlobalTheory.GxConj.fam_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:11:51.207663+00:00
-- url     : https://prove2.me/submissions/2ab78793-a654-4941-b2de-29f0c8869d99

import Mathlib
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
import Definitions.hex_2c.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_WeightConstA
import Definitions.hex_b6.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GxDoubleCoset
import Theorems.hex_b6.hex_bd.Thm_GlobalTheory_GxConj_fam_last
import Theorems.hex_ce.hex_a6.Thm_GlobalTheory_GxConj_fam_castSucc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ComplexConjugate ENNReal
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
noncomputable section
open GlobalTheory GlobalTheory.GxConj
variable {r n : ℕ}
namespace GlobalTheory.GxConj
theorem _root_.solution (e : Fin r → Fin n → ℂ) (z : Fin n → ℂ) (A : Matrix (Fin n) (Fin n) ℂ) (h : InS e z A)
    (a : Fin (r + 1)) : (A - 1) *ᵥ fam e z a ∈ Submodule.span ℂ (fam e z '' {b | b < a}) := by
  refine Fin.lastCases ?_ (fun a => ?_) a
  · rw [fam_last]
    refine Submodule.span_mono ?_ h.2
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨b.castSucc, Fin.castSucc_lt_last b, fam_castSucc e z b⟩
  · rw [fam_castSucc]
    refine Submodule.span_mono ?_ (h.1 a)
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨b.castSucc, hb, fam_castSucc e z b⟩
end GlobalTheory.GxConj
