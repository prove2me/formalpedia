-- Prove2me | solution 1 for GlobalTheory.CongOpenSmall.coe_one_apply
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:48:08.280378+00:00
-- url     : https://prove2.me/submissions/92289231-0e7e-4b6f-8ba8-7b2fb3945a7a

import Mathlib
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_29.hex_29.Def_ReciprocityTheory_GeneralLinearIntegers_AlgebraMapIntMemOint
import Definitions.hex_45.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdicCompletionCongruenceSubgroupsOpenCompactSmal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.CongOpenSmall
variable {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) (a : ℕ)
variable {w a}
theorem solution (i j : Fin a) :
    (((1 : Matrix (Fin a) (Fin a) (w.adicCompletionIntegers E)) i j : w.adicCompletionIntegers E) :
      w.adicCompletion E) = (1 : Matrix (Fin a) (Fin a) (w.adicCompletion E)) i j := by
  rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
