-- Prove2me | Theorems.hex_23.hex_f1.Thm_GlobalTheory_HeightCounting_FitRho_castQ_alg
-- name    : GlobalTheory.HeightCounting.FitRho.castQ_alg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:10:17.040545+00:00
-- url     : https://prove2.me/theorems/23f1a509-aade-554d-ad29-12bb09da71a7
-- title:
--   Fit Rho: cast Q alg
-- statement:
--   The Fit Rho construction uses the cast Q alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CharpolyFinOne.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CharpolyFinOne.lean#L19-L23

import Definitions.hex_dd.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonemptyAllIff
import Definitions.hex_91.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalInvariantsMatchSemisimple
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NotMemPlacesOverOfNe
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LatticeConditions
import Definitions.hex_a4.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharpolyFinOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FitRho
open Formalism.L2.NR

theorem GlobalTheory.HeightCounting.FitRho.castQ_alg {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (h : p = q) (z : ℤ_[p]) (z' : ℤ_[q]) (hz : HEq z z') :
    (castQ h).symm (algebraMap ℚ_[q] (Qbar q) (z' : ℚ_[q])) = algebraMap ℚ_[p] (Qbar p) (z : ℚ_[p]) := by sorry
