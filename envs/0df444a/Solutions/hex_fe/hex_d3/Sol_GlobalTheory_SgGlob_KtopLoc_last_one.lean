-- Prove2me | solution 1 for GlobalTheory.SgGlob.KtopLoc_last_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:17:43.894372+00:00
-- url     : https://prove2.me/submissions/1aebeb3a-0736-4874-8591-c9457b104368

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsHaarSplit
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_6e.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FractionFieldToGenericStalkAlgebraMapEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel IsDedekindDomain NumberField ComplexConjugate Formalism.MainNotions.S.Loc
open scoped Classical
open GlobalTheory GlobalTheory.SgGlob
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
theorem solution (M : Model F E) (τ : E) {r : ℕ} {w w' : Pt E (r + 1)} {h h' : Pt E r} {t t' : Eˣ}
    (hw : w.blocks = h.blocks ++ [(t, 1)]) (hw' : w'.blocks = h'.blocks ++ [(t', 1)]) :
    KtopLoc M τ w w' = if t = t' then M.CuspSpanExtension ((t : E) - τ) h h' else 0 := by
  have key : ∀ {w : Pt E (r + 1)} {h : Pt E r} {t : Eˣ} (_ : w.blocks = h.blocks ++ [(t, 1)]) (H : LastOne w),
      H.choose = (h, t) := by
    intro w h t hw H
    have e := hw.symm.trans H.choose_spec
    have e1 := List.append_inj_left' e rfl
    have e2 := List.append_inj_right' e rfl
    refine Prod.ext ?_ (by simpa using e2.symm)
    generalize H.choose.1 = k at e1
    cases h; cases k; simpa using e1.symm
  have H : LastOne w := ⟨(h, t), hw⟩
  have H' : LastOne w' := ⟨(h', t'), hw'⟩
  unfold KtopLoc
  rw [dif_pos H, dif_pos H', key hw H, key hw' H']
