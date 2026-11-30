-- Prove2me | solution 1 for GlobalTheory.RectBlockVolume.reidx_mp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:47:16.022205+00:00
-- url     : https://prove2.me/submissions/a664d95d-b5c8-4021-b4c2-16e9fff982f1

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_03.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockVolumeProd
import Definitions.hex_88.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatrixEntrywiseProductMeasureUniformizerPowerBox
import Definitions.hex_b4.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainStepIdentities
import Definitions.hex_4d.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValTwoBlockParahoricInfTorusConjBlockwise
import Definitions.hex_e2.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MatrixMeasureTopBlockIntegralGLMaxIdeal
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.IndefR.Datum
open scoped NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.RectBlockVolume
variable {k : Type} [MeasurableSpace k] (ν : Measure k) [SigmaFinite ν]
namespace GlobalTheory.RectBlockVolume
theorem _root_.solution (r a' b' : ℕ) :
    MeasurePreserving (reidx (k := k) r a' b') (GlobalTheory.SplitWeil.volM ν (Fin r ⊕ Fin b') (Fin r ⊕ Fin a'))
      (GlobalTheory.SplitWeil.volM ν (Fin (r + b')) (Fin (r + a'))) := by
  have h1 := measurePreserving_pi (fun _ : Fin r ⊕ Fin b' => Measure.pi fun _ : Fin r ⊕ Fin a' => ν)
    (fun _ => Measure.pi fun _ : Fin (r + a') => ν)
    (fun _ => measurePreserving_piCongrLeft (fun _ : Fin (r + a') => ν) finSumFinEquiv)
  have h2 := measurePreserving_piCongrLeft (fun _ : Fin (r + b') => Measure.pi fun _ : Fin (r + a') => ν)
    finSumFinEquiv
  exact h2.comp h1
end GlobalTheory.RectBlockVolume
