-- Prove2me | solution 2 for GlobalTheory.T.sameAt_of_localization_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:07:59.93016+00:00
-- url     : https://prove2.me/submissions/ea88cc09-2d34-456a-a566-cec39154706f

import Mathlib
import Definitions.hex_cb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SameAtOfLocalizationEq
import Mathlib
import Definitions.hex_95.hex_1c.Def_Formalism_LocalToGlobal_Columns_HeckeInertComm
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_85.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PatchAtSelf
import Definitions.hex_5b.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SameAtOfLocalizationEqStatement
import Theorems.hex_83.hex_a8.Thm_GlobalTheory_sameAt_of_localized_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Formalism.L2.Col GlobalTheory.InertExchange
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} (Q : HeightOneSpectrum (𝓞 E)) (A B : Submodule (𝓞 E) (Sp E n)), Submodule.IsLattice E A → Submodule.IsLattice E B → localization₂ Q.asIdeal A = localization₂ Q.asIdeal B → SameAt Q A B := by
  first | exact @GlobalTheory.sameAt_of_localized_eq | exact GlobalTheory.sameAt_of_localized_eq | (intros; apply GlobalTheory.sameAt_of_localized_eq <;> assumption)
end _root_.GlobalTheory.T
