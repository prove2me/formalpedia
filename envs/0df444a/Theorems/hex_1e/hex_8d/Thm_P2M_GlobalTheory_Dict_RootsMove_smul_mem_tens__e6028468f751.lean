-- Prove2me | Theorems.hex_1e.hex_8d.Thm_P2M_GlobalTheory_Dict_RootsMove_smul_mem_tens__e6028468f751
-- name    : P2M_GlobalTheory_Dict_RootsMove_smul_mem_tens__e6028468f751
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:14:40.010609+00:00
-- url     : https://prove2.me/theorems/1e8d74b5-b56e-5d4a-8d28-e06c7d9b3136
-- title:
--   P2 M Global Theory Dict Roots Move smul mem tens  e6028468f751: P2 M Global Theory Dict Roots Move smul mem tens  e6028468f751
-- statement:
--   The P2 M Global Theory Dict Roots Move smul mem tens  e6028468f751 construction uses the P2 M Global Theory Dict Roots Move smul mem tens  e6028468f751 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/RootsLevelPointsSameVacuumTranslates.lean#L233-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/RootsLevelPointsSameVacuumTranslates.lean#L233-L245

import Mathlib
import Definitions.hex_8c.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IntMIffInt
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_6c.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ThetaSpanAdjoint
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_f4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DualHalfLevelMarkingExistsAndMatch
import Definitions.hex_fe.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RootsLevelPointsSameVacuumTranslates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict GlobalTheory.Phase GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAdjointCongruence
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.RootsMove
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r n g : ℕ} {H : Host E} {Dw : Datum H}
  {l : Geo.Tor.Level H} {X : Data E r} {L : Lt E r}
omit [IsCMField E]

theorem P2M_GlobalTheory_Dict_RootsMove_smul_mem_tens__e6028468f751 {Λ Λ' : Lt E n} {s : E} (hh : ∀ v ∈ Λ, s • v ∈ Λ')
    {y : Matrix (Fin n) (Fin r) E} (hy : y ∈ tens Λ L) : s • y ∈ tens Λ' L := by sorry

alias «GlobalTheory».«Dict».«RootsMove».«smul_mem_tens'» := P2M_GlobalTheory_Dict_RootsMove_smul_mem_tens__e6028468f751
