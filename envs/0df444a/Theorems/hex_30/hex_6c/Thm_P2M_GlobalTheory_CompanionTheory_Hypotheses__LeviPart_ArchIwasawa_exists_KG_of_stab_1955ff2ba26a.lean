-- Prove2me | Theorems.hex_30.hex_6c.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_ArchIwasawa_exists_KG_of_stab_1955ff2ba26a
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_ArchIwasawa_exists_KG_of_stab_1955ff2ba26a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:06:23.824593+00:00
-- url     : https://prove2.me/theorems/306c8029-c321-55b2-87fa-618d1a1aa83e
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part Arch Iwasawa exists KG of stab 1955ff2ba26a: P2 M Global Theory Companion Theory Hypotheses  Levi Part Arch Iwasawa exists KG of stab 1955ff2b
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part Arch Iwasawa exists KG of stab 1955ff2ba26a construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part Arch Iwasawa exists KG of stab 1955ff2ba26a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/MinimalParabolicUnipotentLeviDecomp.lean#L98-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/MinimalParabolicUnipotentLeviDecomp.lean#L98-L128

import Mathlib
import Definitions.hex_8e.hex_22.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsKInfEqMul
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_51.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProjArchOfInfEmbArchPi
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_5a.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MinimalParabolicUnipotentLeviDecomp
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct ComplexOrder
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.ArchIwasawa

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_ArchIwasawa_exists_KG_of_stab_1955ff2ba26a {n : ℕ} {e : Fin n → Bool} {f k : Matrix (Fin n) (Fin n) ℂ} (hf : IsUnit f)
    (hk1 : kᴴ * (fᴴ * Formalism.REAL.Jm e * f) * k = fᴴ * Formalism.REAL.Jm e * f) (hk2 : kᴴ * (fᴴ * f) * k = fᴴ * f) :
    ∃ κ : Formalism.REAL.KG e, k = f⁻¹ * Formalism.REAL.toMK κ * f := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«ArchIwasawa».«exists_KG_of_stab» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_ArchIwasawa_exists_KG_of_stab_1955ff2ba26a
