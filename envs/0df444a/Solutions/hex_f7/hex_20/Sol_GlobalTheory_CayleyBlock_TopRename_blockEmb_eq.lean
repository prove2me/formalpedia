-- Prove2me | solution 1 for GlobalTheory.CayleyBlock.TopRename.blockEmb_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T18:48:36.435109+00:00
-- url     : https://prove2.me/submissions/093c5a26-4b4c-45c4-84fd-7890cc5bd369

import Mathlib
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_ac.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockSymApply
import Definitions.hex_6c.hex_d5.Def_ReciprocityTheory_DualLattices_DetPolyMulCayleyOmegaPow
import Definitions.hex_da.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockGraph
import Definitions.hex_b2.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopDegreeFormCoeffRenameCayleyBlockSymbolEmbeddi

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
open MvPolynomial ReciprocityTheory.PGsh GlobalTheory.CayleyBlock
open GlobalTheory GlobalTheory.CayleyBlock
open GlobalTheory.CayleyBlock.TopRename
variable {p q : ℕ} (hc : Fintype.card (Unit × Fin p × Fin q) = p * q)
namespace GlobalTheory.CayleyBlock.TopRename
theorem _root_.solution (x : Fin q × Fin p × Fin p) :
    blockEmb hc x = (idx hc (x.2.1, x.1), idx hc (x.2.2, x.1)) := rfl
end GlobalTheory.CayleyBlock.TopRename
