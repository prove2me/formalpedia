-- Prove2me | Theorems.hex_27.hex_d8.Thm_GlobalTheory_PolFan_ConsMult_exists_int_rel
-- name    : GlobalTheory.PolFan.ConsMult.exists_int_rel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:05:33.2601+00:00
-- url     : https://prove2.me/theorems/27d8ca45-44bc-5c99-919d-d633497794cd
-- title:
--   Cons Mult: exists int rel
-- statement:
--   The Cons Mult construction uses the exists int rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CellMultiplicityPositiveCone.lean#L194-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CellMultiplicityPositiveCone.lean#L194-L247

import Mathlib
import Definitions.hex_98.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultCellsAmong
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_eb.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfToRealRel
import Definitions.hex_02.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAdmissibleFanOfCellMultOneCMField
import Definitions.hex_a1.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellMultiplicityPositiveCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
noncomputable section
open GlobalTheory GlobalTheory.PolFan
open GlobalTheory.PolFan.ConsMult
variable {M : Type} [AddCommGroup M]

theorem GlobalTheory.PolFan.ConsMult.exists_int_rel {O : Type} [CommRing O] {bar : O → O} {X : Type} [AddCommGroup X] [Module O X] {m : ℕ}
    (δ : Fin m → balForms bar X) (β : balForms bar X) (c : Fin m → ℝ) (hli : LinearIndependent ℤ δ)
    (hc : toReal (β : LinearMap.BilinForm ℤ X) = ∑ i, c i • toReal (δ i : LinearMap.BilinForm ℤ X)) :
    ∃ (k : ℤ) (a : Fin m → ℤ), k ≠ 0 ∧ k • β = ∑ i, a i • δ i ∧ ∀ i, (k : ℝ) * c i = a i := by sorry
