-- Prove2me | Theorems.hex_37.hex_5f.Thm_GlobalTheory_T_isClosed_specialUnitarySupportedAtPlaces
-- name    : GlobalTheory.T.isClosed_specialUnitarySupportedAtPlaces
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:40:05.993197+00:00
-- url     : https://prove2.me/theorems/375f4075-55d7-58f2-9c9b-c06520e978e7
-- title:
--   T: is Closed special Unitary Supported At Places
-- statement:
--   The T construction uses the is Closed special Unitary Supported At Places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClosedSpecialUnitarySupportedAtPlacesStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClosedSpecialUnitarySupportedAtPlacesStatement.lean#L11-L12

import Mathlib
import Definitions.hex_d9.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedSpecialUnitarySupportedAtPlaces
import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_5a.hex_1f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_PlaneStrongApproxGeneratorImports
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_d6.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureDivMem
import Definitions.hex_17.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedSpecialUnitarySupportedAtPlacesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published
open scoped TensorProduct Pointwise
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isClosed_specialUnitarySupportedAtPlaces : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E) (ε : AF F), IsClosed (SUSupp σ J ε) := by sorry
