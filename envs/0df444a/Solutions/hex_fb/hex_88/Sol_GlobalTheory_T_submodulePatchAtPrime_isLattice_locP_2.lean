-- Prove2me | solution 2 for GlobalTheory.T.submodulePatchAtPrime_isLattice_locP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:22:51.530898+00:00
-- url     : https://prove2.me/submissions/22b0c437-3aa3-4389-bd45-de40ae7b787a

import Mathlib
import Definitions.hex_4f.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubmodulePatchAtPrimeIsLatticeLocP
import Mathlib
import Definitions.hex_95.hex_1c.Def_Formalism_LocalToGlobal_Columns_HeckeInertComm
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_85.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PatchAtSelf
import Definitions.hex_d5.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubmodulePatchAtPrimeIsLatticeLocPStatement
import Theorems.hex_3f.hex_91.Thm_GlobalTheory_InertExchange_patchAt_isLattice_locP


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
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} (P : HeightOneSpectrum (𝓞 E)) (A B : Submodule (𝓞 E) (Sp E n)), Submodule.IsLattice E A → Submodule.IsLattice E B → Submodule.IsLattice E (patchAt P A B) ∧ ∀ Q : HeightOneSpectrum (𝓞 E), localization₂ Q.asIdeal (patchAt P A B) = localization₂ Q.asIdeal (if Q = P then A else B) := by
  first | exact @GlobalTheory.InertExchange.patchAt_isLattice_locP | exact GlobalTheory.InertExchange.patchAt_isLattice_locP | (intros; apply GlobalTheory.InertExchange.patchAt_isLattice_locP <;> assumption)
end _root_.GlobalTheory.T
