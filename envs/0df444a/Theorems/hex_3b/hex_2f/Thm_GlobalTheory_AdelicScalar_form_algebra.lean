-- Prove2me | Theorems.hex_3b.hex_2f.Thm_GlobalTheory_AdelicScalar_form_algebra
-- name    : GlobalTheory.AdelicScalar.form_algebra
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:47:07.17806+00:00
-- url     : https://prove2.me/theorems/3b2ff896-8016-5492-9ba2-5ccc86c4c74d
-- title:
--   Adelic Scalar: form algebra
-- statement:
--   The Adelic Scalar construction uses the form algebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLinearLift.lean#L95-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLinearLift.lean#L95-L101

import Mathlib
import Definitions.hex_54.hex_ba.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_MassNumeric
import Definitions.hex_48.hex_f6.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_HostTorsionOrderLe
import Definitions.hex_d8.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormOfClassSums
import Definitions.hex_72.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
open scoped TensorProduct InnerProductSpace
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues
open GlobalTheory GlobalTheory.AdelicScalar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.AdelicScalar.form_algebra {κ : Type} [Fintype κ] (N Vol H P nrm dO J : ℝ) (E x y cb c0 : ℂ) (t : κ → ℂ) (hc : c0 = H)
    (hx : x = (N : ℂ) ^ 2 * ∑ k, t k) (ht : ∀ k, t k = (Vol : ℂ) * (c0 * ((P : ℂ) * (nrm : ℂ) * (E / (dO : ℂ))) * cb * (J : ℂ)))
    (hy : y = (N : ℂ) * cb) : x = (((P * (N * Fintype.card κ * Vol * H * nrm / dO * J) : ℝ) : ℂ) * E) * y := by sorry
