-- Prove2me | Theorems.hex_1e.hex_62.Thm_GlobalTheory_CompBij_frames_nonempty
-- name    : GlobalTheory.CompBij.frames_nonempty
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T04:40:55.929208+00:00
-- url     : https://prove2.me/theorems/1e6266d1-15e5-5c91-8175-bb18bacd905e
-- title:
--   Comp Bij: frames nonempty
-- statement:
--   The Comp Bij construction uses the frames nonempty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExistsBijectiveKappa.lean#L25-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExistsBijectiveKappa.lean#L25-L41

import Mathlib
import Definitions.hex_33.hex_a7.Def_Formalism_LocalToGlobal_ProjectiveLattices_RatRgOfSecRat
import Definitions.hex_d9.hex_ff.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveInstSt
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_cb.hex_60.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsGenericComponentPointsOffMeagre
import Definitions.hex_88.hex_14.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvCEqZeroIffRdUEqZero
import Definitions.hex_5e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CompUniqueOfReading
import Definitions.hex_7e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CountableFractionRingMvPolynomial
import Definitions.hex_06.hex_28.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LinearDisjointAlgebraicClosure
import Definitions.hex_68.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsBijectiveKappa
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.CompBij
open NumberField Topology ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}

theorem GlobalTheory.CompBij.frames_nonempty (X : Data E r) : X.dom.Nonempty := by sorry
