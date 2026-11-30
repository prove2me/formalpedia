-- Prove2me | Theorems.hex_11.hex_fe.Thm_GlobalTheory_FrameUnif_Tests_sign_genus_one
-- name    : GlobalTheory.FrameUnif.Tests.sign_genus_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:13:41.062641+00:00
-- url     : https://prove2.me/theorems/11fe75dc-c255-423c-88b5-3feca02d7096
-- title:
--   Tests: sign genus one
-- statement:
--   The Tests construction uses the sign genus one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ExistenceOfLattices/PowFourComplementaryModEight.lean#L67-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ExistenceOfLattices/PowFourComplementaryModEight.lean#L67-L70

import Mathlib
import Definitions.hex_eb.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_NormConst
import Definitions.hex_e5.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PowFourComplementaryModEight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameUnif GlobalTheory.FrameUnif.Tests
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}

theorem GlobalTheory.FrameUnif.Tests.sign_genus_one (t : ℂ) (ht : 0 < t.im) :
    (hermForm (g := 1) (fun _ _ => ((t.im⁻¹ : ℝ) : ℂ)) (fun _ => 1) (fun _ => t)).im =
      -(omegaStd (h := 1) (Pi.single (Sum.inl 0) 1) (Pi.single (Sum.inr 0) 1) : ℤ) := by sorry
