-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.intPol_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:26:56.426642+00:00
-- url     : https://prove2.me/submissions/7eb5a0b8-c968-4d01-b9c6-9b4946dde9a0

import Definitions.hex_c3.hex_98.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_MapFloorMono
import Definitions.hex_ea.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SymInt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (O : Type) [CommRing O] [IsDomain O] {σ : Type*} {P : MvPolynomial σ (KK O)} (h : P ∈ IntPol O σ) :
    P ∈ IntAlg O σ := by
  obtain ⟨Q, hQ⟩ := LinearMap.mem_range.mp h
  exact (AlgHom.mem_range _).mpr ⟨Q, hQ⟩
end Formalism.MainNotions.ColumnSystems.Pf
