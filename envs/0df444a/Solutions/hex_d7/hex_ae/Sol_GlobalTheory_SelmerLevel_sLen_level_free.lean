-- Prove2me | solution 1 for GlobalTheory.SelmerLevel.sLen_level_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:32:31.965777+00:00
-- url     : https://prove2.me/submissions/3accc8c9-cce5-466b-a885-3aa9c466a677

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_8a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthBaseChangeQuotientOfMapMaximalIdeal
import Definitions.hex_72.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompatibleCoboundaries
import Theorems.hex_cb.hex_4e.Thm_GlobalTheory_SelmerLevel_sLen_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SelmerLevel
namespace GlobalTheory.SelmerLevel
theorem _root_.solution (D : D7) (i : D.ntw.Tw) (s : D.ntw.Sig i) (k k' : ℕ)
    (Q : Finset (HeightOneSpectrum (𝓞 D.host.E))) :
    Formalism.MainNotions.BlochKatoReduction.Gen.sLen (Formalism.MainNotions.BlochKatoReduction.bk0 D) i s k Q 1 =
      Formalism.MainNotions.BlochKatoReduction.Gen.sLen (Formalism.MainNotions.BlochKatoReduction.bk0 D) i s k' Q 1 := by
  rw [sLen_eq, sLen_eq]
end GlobalTheory.SelmerLevel
