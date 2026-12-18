-- Prove2me | Theorems.hex_37.hex_f8.Thm_GlobalTheory_UPel_HT_Gen_HeckeGen_exists_immersion
-- name    : GlobalTheory.UPel.HT.Gen.HeckeGen.exists_immersion
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T07:27:55.352245+00:00
-- url     : https://prove2.me/theorems/37f83870-9f19-5206-8130-7c144404d24b
-- title:
--   Hecke Gen: exists immersion
-- statement:
--   The Hecke Gen construction uses the exists immersion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodsSpanPureDecomposition.lean#L404-L410
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodsSpanPureDecomposition.lean#L404-L410

import Mathlib
import Definitions.hex_19.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsGHeckeMapForget
import Definitions.hex_01.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericHeckeMap
import Definitions.hex_58.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHeckeTranslateHarrisTaylorPullbackBase
import Definitions.hex_c0.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenModelEqGenericFibreStatement
import Definitions.hex_61.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeMapFiniteEtaleSurjectiveStatement
import Definitions.hex_59.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorIntegralModelNonemptyStatement
import Definitions.hex_a0.hex_20.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoIffBijectiveOverAlgClosed
import Definitions.hex_ba.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodsSpanPureDecomposition
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_33.hex_58.Thm_GlobalTheory_ZH_GradedCharts_exists_immersion
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.Gen.HeckeGen
variable {p : ℕ} [Fact p.Prime] {D : Datum p}
open MonObj HeckeRestrict
variable {R : Type} [CommRing R]
variable [Algebra ℚ R]

theorem GlobalTheory.UPel.HT.Gen.HeckeGen.exists_immersion [IsNoetherianRing R] (gb : GBase D.toG R) (N : ℕ) (h3 : 3 ≤ N) (hN : N.Coprime p)
    (M : Model (baseAt gb) N) (X : GenModel gb N) :
    ∃ i : X.X ⟶ M.X, IsOpenImmersion i ∧ IsClosedImmersion i ∧ i ≫ M.s = X.s ∧ IsGPull X.univ M.univ i := by sorry
