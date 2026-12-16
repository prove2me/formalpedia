-- Prove2me | Theorems.hex_36.hex_97.Thm_GlobalTheory_CongMatch_unit_product_rescale_disjoint_finsets
-- name    : GlobalTheory.CongMatch.unit_product_rescale_disjoint_finsets
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:23:27.31268+00:00
-- url     : https://prove2.me/theorems/3697c74e-827d-55f3-9770-dc2e6da55f14
-- title:
--   Cong Match: unit product rescale disjoint finsets
-- statement:
--   The Cong Match construction uses the unit product rescale disjoint finsets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CongruenceSubgroupIndicatorWeight.lean#L19-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CongruenceSubgroupIndicatorWeight.lean#L19-L39

import Mathlib
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_f6.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnramifiedQuadraticDatumAtInertPlace
import Definitions.hex_0a.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdentityOfPrincipalCongruenceStatement
import Definitions.hex_af.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisUnitMatchAllRanksStatement
import Definitions.hex_a6.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitLemmaLieAlgebraUnitaryGroupOfJacquetRallisStatement
import Definitions.hex_a8.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmallConjFixedOfValuationStatement
import Definitions.hex_dd.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvolutiveAlgebraAdjoinRootSelfReciprocalStatement
import Definitions.hex_3e.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValResultantCharpolyShiftedUnitAdjoinRootStatement
import Definitions.hex_af.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableTwistedOrbitalIntegralIntegralNormCongruenStatement
import Definitions.hex_cb.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralLevelFunctionInertEqLatticStatement
import Definitions.hex_78.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaOrbitalIntegralCongruenceInertLatticeCountStatement
import Definitions.hex_1a.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CongruenceSubgroupIndicatorWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT
open scoped Classical
open GlobalTheory GlobalTheory.CongMatch

theorem GlobalTheory.CongMatch.unit_product_rescale_disjoint_finsets (q : ℕ) (hq : q ≠ 0) (v : ℤ) (N : ℕ) (X : ℚ) :
    ((-((Real.sqrt (((q ^ 2 : ℕ)) : ℝ) : ℝ) : ℂ)) ^ N)⁻¹ * ((((-(q : ℚ)) ^ (-(v - ((N : ℕ) : ℤ))) * X : ℚ)) : ℂ) =
      ((-1 : ℂ) ^ v * ((Real.sqrt ((((q ^ 2 : ℕ)) : ℝ) ^ (-v)) : ℝ) : ℂ)) * (X : ℂ) := by sorry
