-- Prove2me | solution 1 for GlobalTheory.Eis.Conv.bdd_units
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:20:09.972482+00:00
-- url     : https://prove2.me/submissions/d0c4ef21-dd62-4f35-98de-46ac5b05e609

import Mathlib
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValHalfInf
import Definitions.hex_28.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneMemEntries
import Theorems.hex_0d.hex_42.Thm_GlobalTheory_Eis_Conv_Bdd_prod
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.Conv
open Matrix Formalism.UG GlobalTheory.Doubling
open scoped NNReal
variable {Q X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
namespace GlobalTheory.Eis.Conv
theorem _root_.solution [Monoid X] [T1Space X] [ContinuousMul X] {f : Q → Xˣ} (h : Bdd fun q => (f q).1)
    (h' : Bdd fun q => (f q)⁻¹.1) : Bdd f :=
  let ⟨K, hK, h⟩ := h.prod (h'.map MulOpposite.continuous_op)
  ⟨_, Units.isClosedEmbedding_embedProduct.isCompact_preimage hK, h⟩
end GlobalTheory.Eis.Conv
