-- Prove2me | solution 1 for GlobalTheory.SeamTransport.form_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T22:52:50.183638+00:00
-- url     : https://prove2.me/submissions/91c56144-f5b6-4971-88f0-99f779d1c411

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
variable {D : D7} {X : Fields} (s : Seam D X) {a b : ℕ}
variable {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ) (cD : D.what₂.Tau → ℂ)
namespace GlobalTheory.SeamTransport
theorem _root_.solution (z w : TaylorLogMetric.VC D a b) :
    TaylorLogMetric.Hf D (TaylorLogMetric.tor0 D cc δ) z w = HV (ambOf s B χ cD).sc (fun τ => z (s.iT τ)) (fun τ => w (s.iT τ)) := by
  change (∑ τ, ∑ i, ∑ j, z τ i j * (starRingEnd ℂ) (w τ i j)) / (TaylorLogMetric.area (TaylorLogMetric.lamOf D cc δ) : ℂ) =
    (((TaylorLogMetric.area (TaylorLogMetric.lamOf D cc δ))⁻¹ : ℝ) : ℂ) * ∑ τ, ∑ i, ∑ j, z (s.iT τ) i j * (starRingEnd ℂ) (w (s.iT τ) i j)
  rw [Equiv.sum_comp s.iT fun τ => ∑ i, ∑ j, z τ i j * (starRingEnd ℂ) (w τ i j), Complex.ofReal_inv, div_eq_inv_mul]
end GlobalTheory.SeamTransport
