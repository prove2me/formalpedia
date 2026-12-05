-- Prove2me | solution 1 for GlobalTheory.TwBridgeInhab.unitV_inv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:38:39.228134+00:00
-- url     : https://prove2.me/submissions/3b483c91-1355-4f4f-a7ab-3b2f5d3a25e4

import Mathlib
import Definitions.hex_3b.hex_86.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EntryAgree
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Definitions.hex_0a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizer
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_29.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsCompletionTwistDataChainColumns

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge
noncomputable section
open GlobalTheory GlobalTheory.TwBridgeInhab
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K]
theorem solution {P : HeightOneSpectrum (𝓞 E)} (χ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) (a : E) :
    LocE.unitV χ⁻¹ a = (LocE.unitV χ a)⁻¹ := by
  unfold LocE.unitV
  split_ifs <;> simp
