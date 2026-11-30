-- Prove2me | Theorems.hex_33.hex_f7.Thm_P2M_GlobalTheory_AnPer_perCl_add__d3833335d849
-- name    : P2M_GlobalTheory_AnPer_perCl_add__d3833335d849
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:59:51.087386+00:00
-- url     : https://prove2.me/theorems/33f75468-97aa-588d-b14d-e158768e1f15
-- title:
--   P2 M Global Theory An Per per Cl add  d3833335d849: P2 M Global Theory An Per per Cl add  d3833335d849
-- statement:
--   The P2 M Global Theory An Per per Cl add  d3833335d849 construction uses the P2 M Global Theory An Per per Cl add  d3833335d849 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegrationOverCyclesHom.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegrationOverCyclesHom.lean#L19-L27

import Mathlib
import Definitions.hex_55.hex_91.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPeriodHom
import Definitions.hex_f9.hex_81.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_FamUnif
import Definitions.hex_1b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodsExistAffineZeroSectionStatement
import Definitions.hex_aa.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodsOfDeRhamClassesUniqueStatement
import Definitions.hex_5f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegrationOverCyclesHom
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
open TopologicalSpace Filter Topology
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CatCoh GlobalTheory.PeriodFamily
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AnPer

theorem P2M_GlobalTheory_AnPer_perCl_add__d3833335d849 {I : Type} [Fintype I] {g : ℕ} {Λ : Type} [AddCommGroup Λ] {F : Fam I g Λ} (K : Charts F)
    (p q r : Λ →+ Hol F.V) (h : ∀ l, r l = p l + q l) : K.perCl r = K.perCl p + K.perCl q := by sorry

alias «GlobalTheory».«AnPer».«perCl_add'» := P2M_GlobalTheory_AnPer_perCl_add__d3833335d849
