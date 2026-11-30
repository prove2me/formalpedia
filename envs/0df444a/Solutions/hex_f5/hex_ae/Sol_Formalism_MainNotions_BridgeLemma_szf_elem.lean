-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.szf_elem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:02:11.240661+00:00
-- url     : https://prove2.me/submissions/1a557f14-6207-4a2a-8f0d-744a455b1668

import Definitions.hex_9c.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyExponentOfFormalDegree
import Definitions.hex_eb.hex_f6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CriticalLevelLowOfRefined
import Definitions.hex_3a.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaFactorisation
import Definitions.hex_6b.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmRingIdempotentUnitRatioIdentity
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_df.hex_9a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBoundOfNorms
import Theorems.hex_7d.hex_40.Thm_Formalism_MainNotions_BridgeLemma_szf_alg
import Theorems.hex_e0.hex_67.Thm_Formalism_MainNotions_BridgeLemma_szf_supBe
import Theorems.hex_34.hex_41.Thm_Formalism_MainNotions_BridgeLemma_szf_gg_pos
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_dc.hex_31.Thm_Formalism_MainNotions_BridgeLemma_m_eq
import Theorems.hex_e5.hex_32.Thm_Formalism_MainNotions_S_rdE_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset
open scoped nonZeroDivisors NumberField
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : D7) (hka : 0 < D.host.ka) (CA N T T' I : ℝ) (hI : 0 < I) (x : LocalDataRealPlace D) (J : Set ℝ) (a e : ℕ)
    (hae : a + e = 2 * D.R.rS + 1) :
    CA * supBe D (D.host.ka * D.host.rdE / gg D) T T' x J * (CA * (D.host.ka * D.host.rdE / gg D) * N / I) ^ a *
        (D.host.rdE ^ e * gg D) =
      CA * (gg D ^ D.R.m * supBe D D.host.ka T T' x J) * (CA * D.host.ka * N / (gg D * I)) ^ a := by
  have hrd := rdE_pos D
  have hg := szf_gg_pos D
  rw [szf_supBe D _ T T' x J (by positivity), szf_supBe D _ T T' x J hka, m_eq D]
  exact szf_alg _ _ _ CA _ N I a e _ hka hrd hg hI hae
end Formalism.MainNotions.BridgeLemma
