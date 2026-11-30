-- Prove2me | solution 1 for GlobalTheory.uniM_map_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:26:44.288893+00:00
-- url     : https://prove2.me/submissions/d2a30cc0-7159-4fd8-b4b4-ceeb15c05c2e

import Mathlib
import Definitions.hex_3c.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LinkExactAff
import Definitions.hex_07.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_StabDirectedSystem
import Definitions.hex_61.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExactAtLinkSuccUnionTranslateOfCoordOne
import Definitions.hex_ee.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExistsAutomorphismPreservingTranslatesCoordOne
import Definitions.hex_75.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExactAtLinkInUniMOfExactAtMapLinearEquiv
import Definitions.hex_4f.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExactAtLinkInSuccUnionTranslateOfNeNil
import Theorems.hex_9d.hex_cb.Thm_GlobalTheory_T_subClosed_and_perm_and_linearEquiv_invariant_uniM


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix UpperTheory.V.KL
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (ψ : M ≃ₗ[R] M)
    {τ : List M} (hτ : τ ∈ uniM R M) : τ.map ψ ∈ uniM R M := by
  exact ((T.subClosed_and_perm_and_linearEquiv_invariant_uniM R M).2.2 ψ τ).mpr hτ
end GlobalTheory
