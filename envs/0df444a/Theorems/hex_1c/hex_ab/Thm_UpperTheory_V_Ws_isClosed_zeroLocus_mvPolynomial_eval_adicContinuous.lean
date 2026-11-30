-- Prove2me | Theorems.hex_1c.hex_ab.Thm_UpperTheory_V_Ws_isClosed_zeroLocus_mvPolynomial_eval_adicContinuous
-- name    : UpperTheory.V.Ws.isClosed_zeroLocus_mvPolynomial_eval_adicContinuous
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:26:46.673692+00:00
-- url     : https://prove2.me/theorems/1cababb2-c951-52f1-adf0-8a1fedb0543f
-- title:
--   Ws: is Closed zero Locus mv Polynomial eval adic Continuous
-- statement:
--   The Ws construction uses the is Closed zero Locus mv Polynomial eval adic Continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/StabilizerIndexBounds/IsClosedZeroLocusMvPolynomialEvalAdicContinuous.lean#L8-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/StabilizerIndexBounds/IsClosedZeroLocusMvPolynomialEvalAdicContinuous.lean#L8-L64

import Definitions.hex_09.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_UniversalOrdinaryDeterminantRing
import Definitions.hex_6e.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_IsUnitOrIsUnitOfAddOne
import Definitions.hex_96.hex_27.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_LinClosedOfAdic
import Definitions.hex_09.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_StabilizerIndexBounds_IsClosedZeroLocusMvPolynomialEvalAdicContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial Matrix UpperTheory.V
open Filter Topology

theorem UpperTheory.V.Ws.isClosed_zeroLocus_mvPolynomial_eval_adicContinuous :
    ∀ (G A κ ι : Type) [TopologicalSpace G] [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A] [Field κ]
      (j : A →+* κ), Function.Injective j → ∀ a : ι → G → A, (∀ s, Alg.AdicCont (maximalIdeal A) (a s)) →
      ∀ f : MvPolynomial ι κ, IsClosed {g | MvPolynomial.eval (fun s => j (a s g)) f = 0} := by sorry
