-- Prove2me | Theorems.hex_32.hex_55.Thm_GlobalTheory_SeamTransport_deriv_transport
-- name    : GlobalTheory.SeamTransport.deriv_transport
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:07:01.891963+00:00
-- url     : https://prove2.me/theorems/325528da-0ead-527c-8519-a27b8b809c97
-- title:
--   Seam Transport: deriv transport
-- statement:
--   The Seam Transport construction uses the deriv transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FieldIsoLatticesFormTaylorCorrespond.lean#L158-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FieldIsoLatticesFormTaylorCorrespond.lean#L158-L188

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_5c.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SpanImageLeOf
import Definitions.hex_38.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeImageRationalHomLattice
import Definitions.hex_ac.hex_9f.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_ZeroDimA
import Definitions.hex_00.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_Taylor
import Definitions.hex_2f.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FieldIsoLatticesFormTaylorCorrespond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
open GlobalTheory.IdealTransport GlobalTheory.ThetaLatImage
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SeamTransport
variable {ι κ : Type} [Fintype ι] [Fintype κ] {a b : ℕ}

theorem GlobalTheory.SeamTransport.deriv_transport (e : ι ≃ κ) (G : VCx κ a b → ℂ) (hG : ∀ k : ℕ, ContDiff ℂ k G) (m : DVar ι a b →₀ ℕ) :
    derivAt0 (fun z : VCx ι a b => G fun τ => z (e.symm τ)) m = derivAt0 G (m.mapDomain fun v => (e v.1, v.2)) := by sorry
