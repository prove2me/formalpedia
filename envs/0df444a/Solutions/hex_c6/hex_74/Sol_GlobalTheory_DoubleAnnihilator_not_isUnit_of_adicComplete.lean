-- Prove2me | solution 1 for GlobalTheory.DoubleAnnihilator.not_isUnit_of_adicComplete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:39:53.708577+00:00
-- url     : https://prove2.me/submissions/11959276-5b23-4f75-96d6-c84ce05bbe82

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_21.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefficientRingIntegersCompactAdicPropertiesStatement
import Definitions.hex_c1.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfForallAnnihilatorAnnihilatorFieldModInteger

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.DoubleAnnihilator
variable {LL O : Type} [Field LL] [CommRing O] [Algebra O LL]
local notation "QE" => LL ⧸ LinearMap.range (Algebra.linearMap O LL)
namespace GlobalTheory.DoubleAnnihilator
theorem _root_.solution [Nontrivial O] (ℓ : O) (h : IsAdicComplete (Ideal.span {ℓ}) O) :
    ¬ IsUnit ℓ := by
  intro hu
  have htop : Ideal.span {ℓ} = ⊤ := Ideal.span_singleton_eq_top.mpr hu
  rw [htop] at h
  have := h.toIsHausdorff.haus (1 : O) (fun n => by
    rw [Ideal.top_pow, Submodule.top_smul]; exact SModEq.top)
  exact one_ne_zero this
end GlobalTheory.DoubleAnnihilator
