-- Prove2me | solution 2 for GlobalTheory.T.existsUnique_isStandardAdeleChar_unramifiedCM_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T18:45:54.239063+00:00
-- url     : https://prove2.me/submissions/ed16e12d-6e94-4295-8e0f-9864d455f4e7

import Mathlib
import Definitions.hex_8c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUniqueIsStandardAdeleCharUnramifiedCMBase
import Definitions.hex_c9.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LocalDualIndex
import Definitions.hex_18.hex_76.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUniqueIsStandardAdeleCharUnramifiedCMBaseStatement
import Theorems.hex_e0.hex_e8.Thm_GlobalTheory_StdCharUnique_existsUnique_isStdChar_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.LocalDualIndex
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E] (σ : E →ₐ[F] E), IsCMExt F E σ → (∀ x : E, star x = σ x) → Formalism.HermitianLatticesTheory.IsCMUnram E → ∃! ψ₀ : AddChar (AF F) ℂ, IsStdChar F ψ₀ := by
  first | exact @GlobalTheory.StdCharUnique.existsUnique_isStdChar_cm | exact GlobalTheory.StdCharUnique.existsUnique_isStdChar_cm | (intros; apply GlobalTheory.StdCharUnique.existsUnique_isStdChar_cm <;> assumption)
end _root_.GlobalTheory.T
