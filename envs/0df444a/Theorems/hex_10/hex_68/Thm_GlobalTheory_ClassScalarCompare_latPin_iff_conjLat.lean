-- Prove2me | Theorems.hex_10.hex_68.Thm_GlobalTheory_ClassScalarCompare_latPin_iff_conjLat
-- name    : GlobalTheory.ClassScalarCompare.latPin_iff_conjLat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:19:42.359915+00:00
-- url     : https://prove2.me/theorems/10685aff-b6b6-5a2d-94a1-6f6e86da6ad1
-- title:
--   Class Scalar Compare: lat Pin iff conj Lat
-- statement:
--   The Class Scalar Compare construction uses the lat Pin iff conj Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/NotIsOfFinOrderUnitQuot.lean#L125-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/NotIsOfFinOrderUnitQuot.lean#L125-L127

import Mathlib
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
import Definitions.hex_fa.hex_b1.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_DeterminantCharacterIdentity
import Definitions.hex_92.hex_21.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIndexIdeal
import Definitions.hex_eb.hex_88.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmAMemSpanShort
import Definitions.hex_a1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_NotIsOfFinOrderUnitQuot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ClassScalarCompare
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke.AdelicNormWeight GlobalTheory.IndefiniteRowSideFullHecke.DeterminantCharacterIdentity MvPolynomial
open scoped nonZeroDivisors Classical TensorProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {n : ℕ}

theorem GlobalTheory.ClassScalarCompare.latPin_iff_conjLat {Cl : Type} (Lh : Cl → Submodule (𝓞 E) (Fin n → E)) (La : Cl → GenLat E n) :
    LatPin Lh La ↔ ∀ k, La k = conjLat (Lh k) := by sorry
