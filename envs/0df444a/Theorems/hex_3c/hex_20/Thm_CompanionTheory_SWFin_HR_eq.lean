-- Prove2me | Theorems.hex_3c.hex_20.Thm_CompanionTheory_SWFin_HR_eq
-- name    : CompanionTheory.SWFin.HR_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T13:12:12.322082+00:00
-- url     : https://prove2.me/theorems/3c205a3f-6e50-5422-b73c-77326cdd6811
-- title:
--   SWFin: HR eq
-- statement:
--   The SWFin construction uses the HR eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/SiegelWeilFiniteness/Bridge.lean#L22-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/SiegelWeilFiniteness/Bridge.lean#L22-L33

import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_a1.hex_a6.Def_GroundTheory_AutomorphicForms_HermitianExistenceLocal
import Definitions.hex_1b.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_Statements
import Definitions.hex_0e.hex_70.Def_CompanionTheory_AutomorphicTheory_SiegelWeilFiniteness_Bridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.SWFin
open NumberField GroundTheory.Automorphic Module MeasureTheory HeckeCharacterZeroLocus.SiegelWeilU GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped TensorProduct NumberField.AdeleRing
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E]

theorem CompanionTheory.SWFin.HR_eq {M : ℕ} (J : Matrix (Fin M) (Fin M) E) (R : Type) [CommRing R] [Algebra F R] :
    HR R (conj F E).toAlgHom J = unitaryPoints F E J R := by sorry
