-- Prove2me | solution 1 for GlobalTheory.FinLatF.cAF_intAF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:25:51.248789+00:00
-- url     : https://prove2.me/submissions/f45d7cd9-42c7-4d41-8839-1f1fdc4b2205

import Mathlib
import Definitions.hex_ad.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartFPlaceIdem
import Definitions.hex_e1.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionHeisenbergInvariant
import Definitions.hex_61.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergCMRealLineAddNoPhase
import Definitions.hex_2f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsHeisTrivial
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_20.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntAFSmulMemLatOF
import Theorems.hex_33.hex_be.Thm_GlobalTheory_FinLatF_coe_sgOF
import Theorems.hex_9c.hex_13.Thm_GlobalTheory_HeisLineF_cAF_incAF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil
open GlobalTheory GlobalTheory.FinLatF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {nS nT : ℕ}
namespace GlobalTheory.FinLatF
theorem _root_.solution (σ : E →ₐ[F] E) (r : 𝓞 E) : cAF σ (intAF F r) = intAF F (sgOF σ r) := by
  rw [intAF_apply, intAF_apply, GlobalTheory.HeisLineF.cAF_incAF, coe_sgOF]
end GlobalTheory.FinLatF
