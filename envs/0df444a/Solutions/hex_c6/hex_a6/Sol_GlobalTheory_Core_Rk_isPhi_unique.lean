-- Prove2me | solution 1 for GlobalTheory.Core.Rk.isPhi_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:12:57.142266+00:00
-- url     : https://prove2.me/submissions/4b73ed02-d5c8-4372-afeb-dcc04e5471ed

import Mathlib
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open NumberField Formalism.BasicNotions Module
variable (D : D7) (Am : AmbForm D (RowSide.sharp D)) (u : D.what₂.Word)
namespace GlobalTheory.Core.Rk
theorem _root_.solution {Φ Ψ} (h : IsPhi D Am u Φ) (h' : IsPhi D Am u Ψ) : Φ = Ψ := by
  ext x : 1
  apply LinearMap.ext
  intro z
  exact D.what₂.embLL.injective ((h x z).trans (h' x z).symm)
end GlobalTheory.Core.Rk
