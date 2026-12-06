-- Prove2me | Theorems.hex_44.hex_aa.Thm_GlobalTheory_EllU_inv_finPart_mul_mem
-- name    : GlobalTheory.EllU.inv_finPart_mul_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T20:57:28.557488+00:00
-- url     : https://prove2.me/theorems/44aa1331-624c-5a25-b7e4-56f0153b6e05
-- title:
--   Ell U: inv fin Part mul mem
-- statement:
--   The Ell U construction uses the inv fin Part mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsInvariantZmodLift.lean#L40-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsInvariantZmodLift.lean#L40-L43

import Mathlib
import Definitions.hex_97.hex_fe.Def_Development_AbelianVarietyTheory_Statements_EllipticCurveLevels_ClosedAtLConclusionOfMem
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_b2.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinUMulInfU
import Definitions.hex_76.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CompactSpaceDefiniteUnitaryInfinitePoints
import Definitions.hex_9e.hex_01.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsOfFinOrderOfCompactConjMemUnitaryRationalPointStatement
import Definitions.hex_0a.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantLiftOfTrivial
import Definitions.hex_7b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantZmodLift
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.DefU GlobalTheory.CuspRep GlobalTheory.PRep
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.EllU
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.EllU.inv_finPart_mul_mem (g : UA E n) : (finPart g)⁻¹ * g ∈ infU E n := by sorry
