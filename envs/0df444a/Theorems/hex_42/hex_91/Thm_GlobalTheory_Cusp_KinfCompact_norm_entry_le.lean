-- Prove2me | Theorems.hex_42.hex_91.Thm_GlobalTheory_Cusp_KinfCompact_norm_entry_le
-- name    : GlobalTheory.Cusp.KinfCompact.norm_entry_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:28:00.054484+00:00
-- url     : https://prove2.me/theorems/4291d27d-c53d-5108-a67c-6b08a8b0861e
-- title:
--   Kinf Compact: norm entry le
-- statement:
--   The Kinf Compact construction uses the norm entry le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsCompactKinfAndConj.lean#L42-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsCompactKinfAndConj.lean#L42-L62

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCompactLatticeStabilizerBoundedReal
import Definitions.hex_b9.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompMemGinfC
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_1b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LatHatOpenAndContinuous
import Definitions.hex_a2.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RealAdelesCmFieldEquivComplexCmType
import Definitions.hex_48.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ArchimedeanMatrixUnitaryContinuousMultiplicative
import Definitions.hex_ec.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCompactKinfAndConj
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory GlobalTheory.AutomorphicL2Unitary GlobalTheory.Mem.Th GlobalTheory.Cusp
open Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Cusp GlobalTheory.Cusp.KinfCompact
variable {p q n : ℕ} {A : Matrix (Fin p ⊕ Fin q) (Fin n) ℂ} {B : Matrix (Fin n) (Fin p ⊕ Fin q) ℂ}
  {G m : Matrix (Fin n) (Fin n) ℂ}

theorem GlobalTheory.Cusp.KinfCompact.norm_entry_le (hA : Aᴴ * Formalism.UG.Jpq p q * A = G) (h1 : B * A = 1) (h2 : A * B = 1) (hm : mᴴ * G * m = G)
    (h : Formalism.UG.Jpq p q * (A * m * B) = A * m * B * Formalism.UG.Jpq p q) (i j : Fin n) :
    ‖m i j‖ ≤ ∑ c, ∑ a, ‖B i a‖ * ‖A c j‖ := by sorry
