-- Prove2me | solution 1 for GlobalTheory.Mem.LiteralAutomorphy.JoinOut.intro
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T11:37:42.265204+00:00
-- url     : https://prove2.me/submissions/c9eda8f0-a4ae-4267-909d-6fb7e3ad2e0b

import Mathlib
import Definitions.hex_95.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BhattScholzeCrystallineLattices
import Definitions.hex_f3.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmPeriodStatementOfHyp
import Definitions.hex_aa.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesisBundleConversions

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiteralAutomorphy
namespace GlobalTheory.Mem.LiteralAutomorphy
namespace JoinOut
theorem _root_.solution (h₁ : GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds.ToricDenominator) (h₂ : GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport.Transport)
    (h₃ : GlobalTheory.ToricTransport.TwistedTransport) (h₄ : GlobalTheory.IndefiniteRowSideFullHecke.ZetaValueIdeals.ZetaDenominators) (h₅ : GlobalTheory.SqTop.Refl) :
    JoinOut :=
  ⟨h₁, h₂, h₃, h₄, h₅⟩
end JoinOut
end GlobalTheory.Mem.LiteralAutomorphy
