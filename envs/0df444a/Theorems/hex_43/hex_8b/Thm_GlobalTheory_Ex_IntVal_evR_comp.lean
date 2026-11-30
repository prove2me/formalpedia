-- Prove2me | Theorems.hex_43.hex_8b.Thm_GlobalTheory_Ex_IntVal_evR_comp
-- name    : GlobalTheory.Ex.IntVal.evR_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:05:37.800593+00:00
-- url     : https://prove2.me/theorems/438b1dcf-27d9-52d6-81f1-0bc71290c7a9
-- title:
--   Int Val: ev R comp
-- statement:
--   The Int Val construction uses the ev R comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/DegenerationValuesIntOfAdmissibleBase.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/DegenerationValuesIntOfAdmissibleBase.lean#L17-L26

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_65.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBimultiplicativeOfSecondQuotConst
import Definitions.hex_f9.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationValuesIntOfAdmissibleBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.IntVal

theorem GlobalTheory.Ex.IntVal.evR_comp {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {Y : Scheme.{0}} (r : Sp S ⟶ Y) (U : Y.Opens)
    (h : ⊤ ≤ r ⁻¹ᵁ U) (h' : ⊤ ≤ (spMap f ≫ r) ⁻¹ᵁ U) (a : Γ(Y, U)) :
    evR (spMap f ≫ r) U h' a = f (evR r U h a) := by sorry
