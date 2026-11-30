-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockSectionsRank_proof_dd19ea485619
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:41:40.493277+00:00
-- url     : https://prove2.me/submissions/2e8fac7f-79e5-4844-b3b1-9749c6bcf4d5

import Mathlib
import Definitions.hex_99.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockSectionsRank
import Definitions.hex_2d.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageArith
import Definitions.hex_7c.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageGenDeg
import Definitions.hex_93.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionsRank
import Definitions.hex_c8.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenericFibre
import Definitions.hex_95.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHilbert
import Definitions.hex_dc.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockSectionsRank
import Theorems.hex_09.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockSectionsRank_secM_eq_6ebd3b356017
import Theorems.hex_11.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockSectionsRank_exists_blockBasis_3e6425dc1f50

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
open BlockSectionsRank
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace BlockSectionsRank
theorem _root_.solution (hRank : RankOfSections.Statement) (hGF : GenericFibre.Statement)
    (hSR : SectionsRank.Statement) (hArith : BlockImageArith.Statement) (hDeg : BlockImageGenDeg.Statement) :
    BlockSectionsRank.Statement := by
  intro D K _ _ ι _ Ω _ _ y k₀ hD hY hB
  obtain ⟨r, M, N, x, hx, hind⟩ := exists_blockBasis y k₀
  have hX : IsArithVar (ι := GlobalTheory (Fin r)) (coordIdeal ℤ x) (D + 1) := hArith D K ι Ω y k₀ r M N x hY hB hx hind
  obtain ⟨hprime, hdim⟩ := hGF Ω (Fin r) x D hX
  obtain ⟨C, hC⟩ := hRank (Fin r) _ D hprime hdim
  have hdeg := hDeg D K ι Ω (Fin r) y k₀ M N x hY hB hx
  refine ⟨C, fun n => ?_⟩
  have hrank : (Module.finrank ℤ (secM y (blockDeg k₀ n)) : ℝ) =
      (GroundTheory.Heights₂.Heights.NumbersDVR.hilbFn (ι := GlobalTheory (Fin r))
        ((coordIdeal ℤ x).map (MvPolynomial.map (Int.castRingHom ℚ))) (fun _ => (n : ℤ)) : ℝ) := by
    rw [hSR Ω (Fin r) x n, secM_eq hx n]
    rfl
  have hpow : ((n : ℝ) + 1) ^ ((D : ℝ) - 1) = ((n : ℝ) + 1) ^ (D - 1) := by
    rw [← Real.rpow_natCast, Nat.cast_sub hD, Nat.cast_one]
  have hgd : (genDeg (mCoordIdeal y) D (ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.unitDeg k₀) : ℝ) =
      (GroundTheory.Heights₂.Heights.NumbersDVR.intNum ℚ ((coordIdeal ℤ x).map (MvPolynomial.map (Int.castRingHom ℚ)))
        (fun _ : Fin D => fun _ => (1 : ℤ)) : ℝ) := by
    rw [← hdeg]
    unfold genDeg
    congr!
  have := hC n
  rw [hpow] at this
  rw [hrank, hgd]
  exact this
end BlockSectionsRank
end GroundTheory.Heights₂.Heights.HilbertSamuel
