-- Prove2me | Theorems.hex_2b.hex_d3.Thm_GlobalTheory_WeilDeligne_InertiaSplit_exp_apply_of_eq_zero
-- name    : GlobalTheory.WeilDeligne.InertiaSplit.exp_apply_of_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:51:14.400323+00:00
-- url     : https://prove2.me/theorems/2bd35318-476a-57d5-ad12-00d5b58c4474
-- title:
--   Inertia Split: exp apply of eq zero
-- statement:
--   The Inertia Split construction uses the exp apply of eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EqAlgebraMapOfCharpoly.lean#L36-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EqAlgebraMapOfCharpoly.lean#L36-L45

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_60.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqAlgebraMapOfCharpoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module IsNilpotent
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.InertiaSplit
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.WeilDeligne.InertiaSplit.exp_apply_of_eq_zero (ι : Qbar l ≃+* ℂ) {n : Type} [Fintype n] [DecidableEq n]
    {M : Matrix n n (Qbar l)} (hM : IsNilpotent M) {v : n → ℂ} (hv : toEndC ι M v = 0) :
    toEndC ι (exp M) v = v := by sorry
