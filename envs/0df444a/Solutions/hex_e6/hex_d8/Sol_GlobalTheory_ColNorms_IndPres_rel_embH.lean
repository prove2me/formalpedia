-- Prove2me | solution 1 for GlobalTheory.ColNorms.IndPres.rel_embH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:02:09.31549+00:00
-- url     : https://prove2.me/submissions/645c12c5-c76f-44a5-aa9c-f85bc3f07391

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_d1.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexOfLeNsmul
import Definitions.hex_c5.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalPoints
import Definitions.hex_f2.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeTransportPreservesSelfDual
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_8a.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetIndicatorThetaTorsionTranslates
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.ColNorms GlobalTheory.ColNorms.IndPres
open Formalism.L2.Th1.H
variable {D : D7} {X : Fields} (s : Seam D X) {a b : ℕ}
namespace GlobalTheory.ColNorms.IndPres
theorem _root_.solution (hs : s.Ok) (cc : Ideal (𝓞 D.host.K)) (dl : ℂ) (x : HomE X.E a b) :
    rel s (embH (X.embC s.σ₀) dl x) =
      dl • TaylorLogMetric.embV D (TaylorLogMetric.tor0 D cc dl) (Matrix.of fun i j => s.iE (x (Pi.single j 1) i)) := by
  funext τ i j
  change dl * s.σ₀ (X.emb (s.iT.symm τ) (x (Pi.single j 1) i)) = dl * TaylorLogMetric.embT D τ (s.iE (x (Pi.single j 1) i))
  rw [hs.1, Equiv.apply_symm_apply]
end GlobalTheory.ColNorms.IndPres
