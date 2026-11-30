-- Prove2me | Theorems.hex_24.hex_20.Thm_BookProof_YangMillsFockGapChain_ym_quadForm_eq
-- name    : BookProof.YangMillsFockGapChain.ym_quadForm_eq
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-16T23:46:48.296973+00:00
-- url     : https://prove2.me/theorems/24203f3b-a426-4ec5-80dc-dbf0f8db8477
-- title:
--   `BookProof.YangMillsFockGapChain.ym_quadForm_eq` (x : finiteModeDomain (coreBasis e)) : quadForm (ymHamiltonian (coreRepBasis e) fabc) x = quadForm ((finiteModeDomain (coreBasis e)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterYangMillsFockGapChain`.
--
--   `BookProof.YangMillsFockGapChain.ym_quadForm_eq` (x : finiteModeDomain (coreBasis e)) : quadForm (ymHamiltonian (coreRepBasis e) fabc) x = quadForm ((finiteModeDomain (coreBasis e)).subtype.comp (ymOnePart e fabc)) x
--
--   Formalization note: Lean 4 identifier `BookProof.YangMillsFockGapChain.ym_quadForm_eq`.

-- Generated from ChapterYangMillsFockGapChain.lean — theorem BookProof.YangMillsFockGapChain.ym_quadForm_eq
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_a7.hex_a1.Def_ChapterFockNumberPreservingGap
import Definitions.hex_d1.hex_58.Def_ChapterFockInteractionStability
import Definitions.hex_9d.hex_84.Def_ChapterFockFieldPerturbation
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_09.hex_60.Def_ChapterBandEnclosure
import Mathlib
import Definitions.hex_97.hex_57.Def_ChapterYangMillsFockGapChain
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
open BookProof.FockSecondQuantization
open BookProof.HermiteGalerkin
open BookProof.HermiteProductCore
open BookProof.YangMillsHermite
open BookProof.YangMillsFockGapChain


noncomputable section


open BookProof.FockSecondQuantization BookProof.FockOneParticleGap
open BookProof.FockNumberPreservingGap BookProof.FockInteractionStability
open BookProof.FockFieldPerturbation
open BookProof.FarisLavine BookProof.HermiteGalerkin
open BookProof.YangMillsHermite BookProof.HermiteProductCore
open BookProof.YangMillsFriedrichs BookProof.BandEnclosure

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable (e : ℕ ≃ (Fin 99 →₀ ℕ)) (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)

theorem BookProof.YangMillsFockGapChain.ym_quadForm_eq (x : finiteModeDomain (coreBasis e)) :
    quadForm (ymHamiltonian (coreRepBasis e) fabc) x
      = quadForm ((finiteModeDomain (coreBasis e)).subtype.comp (ymOnePart e fabc)) x := by sorry
