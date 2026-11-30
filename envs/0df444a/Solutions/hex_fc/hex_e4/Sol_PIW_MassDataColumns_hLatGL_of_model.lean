-- Prove2me | solution 1 for PIW.MassDataColumns.hLatGL_of_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:41:49.113525+00:00
-- url     : https://prove2.me/submissions/aa1638c5-9895-48c0-bc34-a374b58001ad

import Definitions.hex_c6.hex_18.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_LocRed
import Definitions.hex_22.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LeviEmbeddingBlock32
import Definitions.hex_f7.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HBlock
import Theorems.hex_79.hex_f3.Thm_PIW_MassDataColumns_psiH_exists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain Formalism.FourierDecayAlt.S3
open scoped Matrix
variable {D : D7}
namespace PIW.MassDataColumns
theorem _root_.solution (X : HidaSetting D) (u : D.what₂.Word) (p : TypX X) (h : HModel X u p) : HLatGL X u p := by
  obtain ⟨ψ, c, hs, hk, hH⟩ := h
  obtain ⟨ψH, hsH, -, hkH⟩ := psiH_exists X u p ψ c hs hk hH
  exact ⟨ψH, hsH, hkH⟩
end PIW.MassDataColumns
