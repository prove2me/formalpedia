-- Prove2me | Theorems.hex_00.hex_f3.Thm_GlobalTheory_TopSteps_FinSummandDim_fSummand_of_codim
-- name    : GlobalTheory.TopSteps.FinSummandDim.fSummand_of_codim
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:20:33.410478+00:00
-- url     : https://prove2.me/theorems/00f30c2c-45f3-5e28-8411-13e0a59bf545
-- title:
--   Fin Summand Dim: f Summand of codim
-- statement:
--   The Fin Summand Dim construction uses the f Summand of codim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BijectiveMaxUnramifiedSubfieldAlgebraMap.lean#L109-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BijectiveMaxUnramifiedSubfieldAlgebraMap.lean#L109-L117

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_eb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantsStableLatticeModIrreducibleEqBot
import Definitions.hex_a2.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BijectiveMaxUnramifiedSubfieldAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TopSteps GlobalTheory.TopSteps.FinSummandDim
open Module TensorProduct
open GlobalTheory.AdmLoc GlobalTheory.TopSteps GlobalTheory.TopSteps.FinSummand Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} (S : TopSit P)

theorem GlobalTheory.TopSteps.FinSummandDim.fSummand_of_codim (hC : S.CrysCalc) (hV : S.Vanish) (hH : S.FreeH)
    (hD : Module.Finite ↥S.LL.1 ↥(DdR (P.PD S.K) (tw S hC).ρ))
    (hd : (finrank ↥S.LL.1 (FiniteCohomology (P.PD S.K) (tw S hC).ρ) : ℤ) = (finrank ↥S.LL.1 ↥(H0V (tw S hC).ρ) : ℤ) +
      ((finrank ↥S.LL.1 ↥(DdR (P.PD S.K) (tw S hC).ρ) : ℤ) -
        finrank ↥S.LL.1 ↥(DdR (P.PD S.K) (tw S hC).ρ ⊓
          FilV (P.PD S.K) (LL := ↥S.LL.1) (V := (tw S hC).V) 0))) : S.FSummand := by sorry
