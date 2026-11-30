-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.ordered_at_ranks_of_tower_hyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:00:42.31101+00:00
-- url     : https://prove2.me/submissions/5d3bb094-1a34-4fa1-b32a-2d76aae187f5

import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_e1.hex_d7.Def_Formalism_FlagUnipotentLattices_ThirdHeightFromSecond
import Definitions.hex_de.hex_94.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ExistsTowerOfLocalSetting
import Theorems.hex_4c.hex_dd.Thm_Formalism_MainNotions_LeviCoordinates_exists_tower_of_local_setting

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.BasicNotions Formalism.BasicNotions.TH
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (D : D7) (X : ThetaX D) (C : ℝ) (h3 : PointsLemma D X) (h4 : Step4 D X) (hT : LocalTransport) :
    OrderedAtRanks D C := by
  intro z c u v b hS hG
  obtain ⟨P, hP, hPe⟩ := exists_tower_of_local_setting D X z c u v b hS
  obtain ⟨μ, π, φ, F, Φ, pos, -, hπ, hπle, hφ, -, hF, hB⟩ := h3 P hP
  have hm : 0 < D.R.m := by
    have := D.R.two_le_m
    omega
  have hDv := (hF 0 hm).2.2.2
  have τ : D.what₂.Tau := D.eTau.symm 1
  have hL := h4 P hP π φ (F 0) pos hπ hπle hφ hDv hB τ
  obtain ⟨e1, e2, e3⟩ := hPe τ
  rw [e1, e2, e3] at hL
  obtain ⟨-, -, hW, hT0, hc, hu, hl, -, -, -⟩ := hS
  exact hT _ _ u v b hu hl hL z c hW hT0 hc
end Formalism.MainNotions.LeviCoordinates
