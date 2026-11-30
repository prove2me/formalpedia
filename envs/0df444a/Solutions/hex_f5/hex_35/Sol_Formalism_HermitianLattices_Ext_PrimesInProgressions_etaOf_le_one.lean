-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.PrimesInProgressions.etaOf_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:22:34.514192+00:00
-- url     : https://prove2.me/submissions/55505316-73ca-4b32-95df-a42384f10772

import Definitions.hex_1c.hex_8d.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_DeuringHeilbronnM
import Definitions.hex_42.hex_fd.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_PNTEOf
import Theorems.hex_92.hex_3a.Thm_Formalism_HermitianLattices_Ext_PrimesInProgressions_etaOf_some
import Theorems.hex_64.hex_35.Thm_Formalism_HermitianLattices_Ext_PrimesInProgressions_etaOf_none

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
theorem _root_.solution (M : ℕ) [NeZero M] : etaOf M ≤ 1 := by
  rcases hE : eOf M with _ | ⟨χ₁, β₁⟩
  · rw [etaOf_none M hE]
  · rw [etaOf_some M χ₁ β₁ hE]
    exact min_le_left _ _
end Formalism.HermitianLattices.Ext.PrimesInProgressions
