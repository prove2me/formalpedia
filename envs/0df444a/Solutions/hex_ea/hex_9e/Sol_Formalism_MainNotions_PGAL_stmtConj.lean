-- Prove2me | solution 1 for Formalism.MainNotions.PGAL.stmtConj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:59:23.955386+00:00
-- url     : https://prove2.me/submissions/5645add1-8da7-4822-ae7a-666446a70326

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_bc.hex_87.Def_Formalism_LocalRingCardinality_DataRRMetric
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_14.hex_c9.Def_Formalism_SharpRestriction_Divisibility_GoodPartEigenspaceKernelSplitting
import Theorems.hex_0d.hex_f8.Thm_Formalism_MainNotions_PGAL_MjPart_ne_bot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PGAL
open Formalism.BasicNotions NumberField
attribute [instance] CjDat.iMt CjDat.iMti CjDat.iMtf CjDat.iMj CjDat.iMji CjDat.iMjf
variable (D : D7) (L : SizeData₂ D) (Z : DivX D) (Y : Loc D Z) (Cj : CjFam D)
namespace Formalism.MainNotions.PGAL
theorem _root_.solution (C : ℝ) (hR : ThetaRationalityOverField D Z Y) (hD : ThetaAdjointPositiveScalar D L Z Y C) (hc : ConjugationNormInvariance D Z Y) : LogEigenvaluesConjugateInvariant D Z Y := by
  intro hdef j h1 h2 π hne s
  obtain ⟨lam, _, hl, _⟩ := hD s j h1 h2 π hne
  rw [hdef j h1 h2 π (MjPart_ne_bot D Z Y hR j h1 h2 π hne) s lam hl,
    hdef j h1 h2 π (MjPart_ne_bot D Z Y hR j h1 h2 π hne) _ lam ((hc j s).2.2 π lam hl)]
end Formalism.MainNotions.PGAL
