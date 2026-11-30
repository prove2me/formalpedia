-- Prove2me | Theorems.hex_01.hex_bd.Thm_GlobalTheory_GlobEig_charpoly_rhoE
-- name    : GlobalTheory.GlobEig.charpoly_rhoE
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:47:35.595674+00:00
-- url     : https://prove2.me/theorems/01bdadeb-e2f2-58de-8ee3-3c953cf5e06e
-- title:
--   Glob Eig: charpoly rho E
-- statement:
--   The Glob Eig construction uses the charpoly rho E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedEigenvaluesClasses.lean#L130-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedEigenvaluesClasses.lean#L130-L133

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

theorem GlobalTheory.GlobEig.charpoly_rhoE (G : HTGroup p) (i : Fin G.m) (x : G.C) :
    (rhoE G i x).charpoly = (G.rho i x).charpoly.map (algebraMap (G.Fw i) (PadicAlgCl p)) := by sorry
