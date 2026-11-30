-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.PrimesInProgressions.deuring_heilbronn_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T09:28:53.762279+00:00
-- url     : https://prove2.me/submissions/e05e54bd-14a8-4b62-a049-2bcbd352b272

import Definitions.hex_e0.hex_dc.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_PNTDHLocalB
import Definitions.hex_6f.hex_7d.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_PNTDHLocal
import Theorems.hex_0d.hex_8f.Thm_Formalism_HermitianLattices_Ext_PrimesInProgressions_dhl_triv
import Theorems.hex_37.hex_bc.Thm_Formalism_HermitianLattices_Ext_PrimesInProgressions_dhl_nontriv
import Theorems.hex_b0.hex_4e.Thm_Formalism_ZeroFreeDirichlet_lfunction_polynomial_growth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Complex Classical
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.PrimesInProgressions
open Formalism.HermitianLattices.Ext.LogarithmicIntegralBounds Formalism.ZeroFreeDirichlet
namespace Formalism.HermitianLattices.Ext.PrimesInProgressions
theorem _root_.solution : DHLocalOf := by
  unfold DHLocalOf DHLocal
  intro hCau
  obtain ⟨C0, hC0⟩ := lfunction_polynomial_growth
  have hlog : 0 ≤ Real.log (max 10400 (52 * C0)) :=
    Real.log_nonneg (by linarith [le_max_left (10400 : ℝ) (52 * C0)])
  refine ⟨150 * (Real.log (max 10400 (52 * C0)) + 2), by linarith, ?_⟩
  intro M inst ψ t hM
  by_cases hψ : ψ = 1
  · subst hψ
    exact dhl_triv hCau _ (le_max_left _ _) M t hM
  · exact dhl_nontriv hCau C0 _ hC0 (by linarith [le_max_left (10400 : ℝ) (52 * C0)])
      (le_max_right _ _) M ψ hψ t hM
end Formalism.HermitianLattices.Ext.PrimesInProgressions
