-- Prove2me | Theorems.hex_46.hex_7f.Thm_GlobalTheory_AdelicMinkowski_isAddFundamentalDomain
-- name    : GlobalTheory.AdelicMinkowski.isAddFundamentalDomain
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:38:24.507084+00:00
-- url     : https://prove2.me/theorems/467fdc28-732e-5949-a578-f7f6ae5e75d5
-- title:
--   Adelic Minkowski: is Add Fundamental Domain
-- statement:
--   The Adelic Minkowski construction uses the is Add Fundamental Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicMinkowskiExistsShortRationalVector.lean#L42-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicMinkowskiExistsShortRationalVector.lean#L42-L45

import Mathlib
import Definitions.hex_a3.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneMemH0WeightZero
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_96.hex_71.Def_CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_GJGlobalModulus
import Definitions.hex_b5.hex_15.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RationalVectorsAdelesFundamentalDomainMassOne
import Definitions.hex_3b.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicMinkowskiExistsShortRationalVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.QSA GlobalTheory.Published
open Matrix
open scoped Quaternion Topology TensorProduct
open MeasureTheory GroundTheory.Global GroundTheory.Automorphic.GJMatrix GroundTheory.Automorphic.GJGlobal.Modulus
open scoped Pointwise
attribute [-instance] Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.measAF
open GlobalTheory GlobalTheory.AdelicMinkowski
variable (F : Type) [Field F] [NumberField F] (n : ℕ)

theorem GlobalTheory.AdelicMinkowski.isAddFundamentalDomain :
    IsAddFundamentalDomain (ratL F n) (Set.univ.pi fun _ : Fin n => fundamentalSet F)
      (adeleMeasurePi F (ι := Fin n)) := by sorry
