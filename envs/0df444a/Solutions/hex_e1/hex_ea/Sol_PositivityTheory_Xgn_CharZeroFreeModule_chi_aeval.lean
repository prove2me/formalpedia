-- Prove2me | solution 1 for PositivityTheory.Xgn.CharZeroFreeModule.chi_aeval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:01:48.246809+00:00
-- url     : https://prove2.me/submissions/635d0215-fb5a-4c23-9ff3-4db86b3a7eb0

import Mathlib
import Definitions.hex_30.hex_34.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CharZeroFreeModule

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.CharZeroFreeModule
open Polynomial
namespace PositivityTheory.Xgn.CharZeroFreeModule
theorem _root_.solution {k V : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (f : Module.End k V) : chi k (Module.AEval' f) = f.charpoly := by
  unfold chi
  rw [← LinearEquiv.charpoly_conj (Module.AEval'.of f) f]
  congr 1
  ext v
  obtain ⟨v, rfl⟩ := (Module.AEval'.of f).surjective v
  simp [LinearEquiv.conj_apply, Module.AEval'.X_smul_of]
end PositivityTheory.Xgn.CharZeroFreeModule
