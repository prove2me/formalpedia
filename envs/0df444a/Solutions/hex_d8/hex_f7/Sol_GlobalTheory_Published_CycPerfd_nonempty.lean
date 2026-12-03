-- Prove2me | solution 1 for GlobalTheory.Published.CycPerfd.nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:01:30.554039+00:00
-- url     : https://prove2.me/submissions/fac3ed1c-501d-4b8c-b44e-858dda2c91a0

import Mathlib
import Definitions.hex_8c.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_XiMulNu
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_fa.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBaseChangePtsBijective
import Definitions.hex_a1.hex_09.Def_ReciprocityTheory_DualLattices_AinfFacts
import Definitions.hex_58.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineThetaEqZeroIffFontaineXiElementDvd
import Definitions.hex_24.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsLogAExtends
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Theorems.hex_30.hex_ec.Thm_GlobalTheory_MemLoc_CrisUnique_exists_isEps
import Theorems.hex_14.hex_4b.Thm_GlobalTheory_MemLoc_IsEps_isPrimitiveRoot_untilt
import Theorems.hex_a0.hex_4c.Thm_GlobalTheory_MemLoc_Model_exists_isEps
import Theorems.hex_25.hex_df.Thm_GlobalTheory_PrincipalCompletion_complete


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector Ideal
open GlobalTheory GlobalTheory.Published
open GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta
attribute [instance] CycPerfd.ring CycPerfd.nonunit CycPerfd.complete
open scoped Formalism.Per
namespace GlobalTheory.Published
namespace CycPerfd
theorem _root_.solution (p : ℕ) [Fact p.Prime] : ∃ S : CycPerfd p, IsPrimitiveRoot (zeta S.ε 1) p := by
  obtain ⟨e, he⟩ := GlobalTheory.MemLoc.Model.exists_isEps p
  exact ⟨CycPerfd.ofIntegers p (Formalism.Per.OC p) (PadicComplexInt.integers p) e he.isPrimitiveRoot_untilt,
    he.isPrimitiveRoot_untilt⟩
end CycPerfd
end GlobalTheory.Published
