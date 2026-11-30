-- Prove2me | Theorems.hex_08.hex_e9.Thm_GlobalTheory_GlobEig_isRoot_inv
-- name    : GlobalTheory.GlobEig.isRoot_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:47:52.767898+00:00
-- url     : https://prove2.me/theorems/08e90b2a-7668-5b1b-b0fd-df08ef48c537
-- title:
--   Glob Eig: is Root inv
-- statement:
--   The Glob Eig construction uses the is Root inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedEigenvaluesClasses.lean#L263-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedEigenvaluesClasses.lean#L263-L311

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_ae.hex_a2.Def_GroundTheory_Brauer_TensorSimple
import Definitions.hex_64.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRootCharpolyOfIsRootMinpoly
import Definitions.hex_55.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedEigenvaluesClasses
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount Polynomial
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.GlobEig
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.GlobEig.isRoot_inv (G : HTGroup p) (i : Fin G.m) (β y : G.Cˣ) (c : ℚˣ)
    (hyc : (y : G.C) * β * sh G y = algebraMap ℚ G.C c * β) (ν : PadicAlgCl p)
    (hν : ((G.rho i (sh G y)).charpoly.map (algebraMap (G.Fw i) (PadicAlgCl p))).IsRoot ν) :
    ((G.rho i ((y⁻¹ : G.Cˣ) : G.C)).charpoly.map (algebraMap (G.Fw i) (PadicAlgCl p))).IsRoot
      (ν * ((c : ℚ) : PadicAlgCl p)⁻¹) := by sorry
