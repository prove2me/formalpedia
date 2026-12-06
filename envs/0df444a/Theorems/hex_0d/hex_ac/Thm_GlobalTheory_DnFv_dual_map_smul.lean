-- Prove2me | Theorems.hex_0d.hex_ac.Thm_GlobalTheory_DnFv_dual_map_smul
-- name    : GlobalTheory.DnFv.dual_map_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:32:49.772026+00:00
-- url     : https://prove2.me/theorems/0dac0482-88d4-5f29-bf68-1dba8c6fb39f
-- title:
--   Dn Fv: dual map smul
-- statement:
--   The Dn Fv construction uses the dual map smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MoveDownLevelFunctionalEq.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MoveDownLevelFunctionalEq.lean#L15-L17

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_76.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReductionModPrimeLevelPrimeSmulEq
import Definitions.hex_56.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MoveDownLevelFunctionalEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.DnFv
open GlobalTheory.LvT.Pts GlobalTheory.Mem.Col2.LvProj
open Formalism.HermitianLatticesTheory (localization₂ dual)

theorem GlobalTheory.DnFv.dual_map_smul {F V : Type} {iF : CommSemiring F} {iV : AddCommMonoid V} {iM : Module F V} (φ : Module.Dual F V) (a : F) (y : V) :
    φ (a • y) = a * φ y := by sorry
