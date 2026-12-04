-- Prove2me | Theorems.hex_03.hex_63.Thm_GlobalTheory_Mem_FieldsEx_isAlgebraic_snd_of_equation
-- name    : GlobalTheory.Mem.FieldsEx.isAlgebraic_snd_of_equation
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:41:36.515402+00:00
-- url     : https://prove2.me/theorems/036387aa-7aa4-5c28-b5b1-c34e033018b7
-- title:
--   Fields Ex: is Algebraic snd of equation
-- statement:
--   The Fields Ex construction uses the is Algebraic snd of equation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsAlgebraicOfEllipticTorsionCoordinatesFinite.lean#L11-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsAlgebraicOfEllipticTorsionCoordinatesFinite.lean#L11-L21

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_65.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeNormOfKummer
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicData
import Definitions.hex_a1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAlgebraicOfEllipticTorsionCoordinatesFinite
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Fld
open scoped nonZeroDivisors IntermediateField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.FieldsEx

theorem GlobalTheory.Mem.FieldsEx.isAlgebraic_snd_of_equation {k L : Type} [Field k] [Field L] [Algebra k L] (A : WeierstrassCurve k)
    (x : k) {y : L} (h : (A.baseChange L).toAffine.Equation (algebraMap k L x) y) : IsAlgebraic k y := by sorry
