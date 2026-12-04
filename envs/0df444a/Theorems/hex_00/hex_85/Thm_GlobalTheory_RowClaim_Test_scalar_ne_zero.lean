-- Prove2me | Theorems.hex_00.hex_85.Thm_GlobalTheory_RowClaim_Test_scalar_ne_zero
-- name    : GlobalTheory.RowClaim.Test.scalar_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:47:22.41934+00:00
-- url     : https://prove2.me/theorems/0085ef91-bcd1-586d-b340-3d6ef4176b94
-- title:
--   Test: scalar ne zero
-- statement:
--   The Test construction uses the scalar ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/HeckeThetaIntegrals/FormulaAtOfSubsingleton.lean#L87-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/HeckeThetaIntegrals/FormulaAtOfSubsingleton.lean#L87-L96

import Definitions.hex_2e.hex_53.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FunKit
import Mathlib
import Definitions.hex_e4.hex_db.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_FormulaAt
import Definitions.hex_e2.hex_fa.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_FormulaAtOfSubsingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest Formalism.IndefR.WeilFull
open GlobalTheory GlobalTheory.RowClaim GlobalTheory.RowClaim.Test
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A} {large₂ : SizeData₂ D}
variable {ch : Choice R} {κ κ' : ℂ} {ze ze' : T → D.what₂.LL}
set_option maxHeartbeats 1600000

theorem GlobalTheory.RowClaim.Test.scalar_ne_zero (hI : InjK) (hC : ConstK) (hF : Formula2K) :
    Big fun {D} _ _ _ _ _ A _ _ _ _ R ch => ch.FieldOK → ∃ κ ze, FormulaAt ch κ ze ∧
      ((∃ t, ∃ x ∈ (A.fam.R t).goodF A.fam.X, R.Th t (R.jX t x) ≠ 0) → κ ≠ 0) := by sorry
