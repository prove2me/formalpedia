-- Prove2me | solution 1 for GlobalTheory.TwistChoice.Reading.pulls_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:50:55.97543+00:00
-- url     : https://prove2.me/submissions/5bf1231a-5f32-433b-aa34-0feaaeb31854

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistChoice
variable {D : D7}
theorem solution {i : D.ntw.Tw} {k : ℕ} {b : Bool} {w : D.what₂.places.Pl} (ρ : Reading i k b w)
    {Q : Finset (PlE D.host)} {ψ : D.ntw.RCG i Q →* (D.ntw.Ok i k)ˣ} (h : ∀ x, ψ x = 1) : ρ.Pulls ψ 1 := by
  exact fun g => by
    rw [h, MonoidHom.one_apply, Units.val_one, Units.val_one, map_one ρ.emb, map_one (algebraMap _ ρ.Oe),
      map_one (algebraMap ρ.Oe _)]
