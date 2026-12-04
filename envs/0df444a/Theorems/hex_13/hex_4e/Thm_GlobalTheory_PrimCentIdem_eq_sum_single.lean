-- Prove2me | Theorems.hex_13.hex_4e.Thm_GlobalTheory_PrimCentIdem_eq_sum_single
-- name    : GlobalTheory.PrimCentIdem.eq_sum_single
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:38:59.596497+00:00
-- url     : https://prove2.me/theorems/134e4390-001b-5fbf-8308-24dac5b3a46c
-- title:
--   Prim Cent Idem: eq sum single
-- statement:
--   The Prim Cent Idem construction uses the eq sum single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimitiveCentralIdempotentEqSimpleRepIdempotent.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimitiveCentralIdempotentEqSimpleRepIdempotent.lean#L15-L18

import Mathlib
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_e1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentsSimpleFDRepFiniteFinsumEqOne
import Definitions.hex_38.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SimpleRepCentralIdempotentIsCentralIdempotent
import Definitions.hex_64.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimitiveCentralIdempotentEqSimpleRepIdempotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.L2 NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial GlobalTheory.Pass GlobalTheory.PendOf
noncomputable section
open GlobalTheory GlobalTheory.PrimCentIdem
open CategoryTheory
variable {Γ : Type} [Group Γ] [Fintype Γ]

theorem GlobalTheory.PrimCentIdem.eq_sum_single (e : MonoidAlgebra ℂ Γ) : e = ∑ q : Γ, MonoidAlgebra.single q (e.coeff q) := by sorry
