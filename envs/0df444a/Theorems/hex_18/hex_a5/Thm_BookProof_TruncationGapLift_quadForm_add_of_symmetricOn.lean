-- Prove2me | Theorems.hex_18.hex_a5.Thm_BookProof_TruncationGapLift_quadForm_add_of_symmetricOn
-- name    : BookProof.TruncationGapLift.quadForm_add_of_symmetricOn
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-17T01:04:28.446975+00:00
-- url     : https://prove2.me/theorems/18a5805b-ce8d-405e-8b2f-c4e3457ae5ee
-- title:
--   `BookProof.TruncationGapLift.quadForm_add_of_symmetricOn` (H : D →ₗ[ℂ] F) (hsym : SymmetricOn D H) (x w : D) : quadForm H (x + w) = quadForm H x + quadForm H w + 2 * (inner ℂ (x :
-- statement:
--   Prove the following Lean 4 theorem from `ChapterTruncationGapLift`.
--
--   `BookProof.TruncationGapLift.quadForm_add_of_symmetricOn` (H : D →ₗ[ℂ] F) (hsym : SymmetricOn D H) (x w : D) : quadForm H (x + w) = quadForm H x + quadForm H w + 2 * (inner ℂ (x : F) (H w) : ℂ).re
--
--   Formalization note: Lean 4 identifier `BookProof.TruncationGapLift.quadForm_add_of_symmetricOn`.

-- Generated from ChapterTruncationGapLift.lean — theorem BookProof.TruncationGapLift.quadForm_add_of_symmetricOn
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Definitions.hex_09.hex_60.Def_ChapterBandEnclosure
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_a7.hex_a1.Def_ChapterFockNumberPreservingGap
import Definitions.hex_d1.hex_58.Def_ChapterFockInteractionStability
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_97.hex_57.Def_ChapterYangMillsFockGapChain
import Mathlib
import Definitions.hex_c0.hex_30.Def_ChapterTruncationGapLift
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
open BookProof.TruncationGapLift


noncomputable section


open BookProof.FarisLavine BookProof.HermiteGalerkin BookProof.BandEnclosure
open BookProof.FockSecondQuantization BookProof.FockOneParticleGap
open BookProof.FockNumberPreservingGap BookProof.FockInteractionStability
open BookProof.YangMillsHermite BookProof.HermiteProductCore
open BookProof.YangMillsFriedrichs BookProof.YangMillsFockGapChain

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {D : Submodule ℂ F}

theorem BookProof.TruncationGapLift.quadForm_add_of_symmetricOn (H : D →ₗ[ℂ] F) (hsym : SymmetricOn D H) (x w : D) :
    quadForm H (x + w) = quadForm H x + quadForm H w
      + 2 * (inner ℂ (x : F) (H w) : ℂ).re := by sorry
