-- Prove2me | solution 1 for GlobalTheory.LastSteps.fnMod_topDatum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:07:10.535151+00:00
-- url     : https://prove2.me/submissions/b4d68022-c5f1-4f7c-86a5-0b8282fb61ad

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_9b.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_FourierColumnIndicator
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_e5.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChainDataGuarded
import Definitions.hex_90.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousOfInvariant
import Definitions.hex_1b.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastTwoStepsGuarded
import Theorems.hex_d0.hex_a2.Thm_GlobalTheory_LastSteps_comp_funLeft_mem
import Theorems.hex_48.hex_24.Thm_GlobalTheory_LastSteps_atNL_last
import Theorems.hex_bc.hex_10.Thm_GlobalTheory_LastSteps_good_fhat
import Theorems.hex_62.hex_a2.Thm_GlobalTheory_LastSteps_good_PhiTop
import Theorems.hex_3a.hex_5e.Thm_GlobalTheory_LastSteps_cOf_top
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_50.Thm_GlobalTheory_LastSteps_Good_mul
import Theorems.hex_99.hex_6f.Thm_GlobalTheory_LastSteps_fnModAt_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TopStep GlobalTheory.IndefiniteRowSideFullHecke.FourierColumnIndicator
noncomputable section
open GlobalTheory GlobalTheory.LastSteps
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
namespace GlobalTheory.LastSteps
theorem _root_.solution (hc : cst.Ok) {m2 : ℕ} (hm : R.m = m2 + 2) (P : rowSG Pr sel mu) (hP : P.1 ∈ Pr.vGs)
    {f : Sp X.E (R.N (m2 + 1)) → X.K} (hf : ColFn P.1 f) : FnMod P.1 (topDatum Ch sel mu cst m2 P f) := by
  refine (fnModAt_iff _ _ _).2 ((good_PhiTop Ch mu hm cst.sharp hP).mul (good_fhat sel mu cst hc P hP hf)
    (fun x => prXp X.E R ∘ₗ x ∘ₗ LinearMap.funLeft X.E X.E (Fin.castAdd (cOf R (m2 + 1))))
    (fun x => atNL X.E (R.N R.m) (R.N R.m - 1) ∘ₗ x) (fun x z => ?_) (fun x z => ?_) fun w => ?_)
  · rw [LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp, LinearMap.comp_smul]
  · rw [LinearMap.comp_add, LinearMap.comp_smul]
  · rw [← LinearMap.comp_assoc, comp_funLeft_mem (cOf_top hm)]
    have key : ∀ v : Sp X.E (R.N R.m), v ∈ stdAt X.E _ P.1 ↔
        prXp X.E R v ∈ stdAt X.E (R.N R.m - 1) P.1 ∧ IntAt P.1 (atNL X.E (R.N R.m) (R.N R.m - 1) v) := fun v => by
      rw [atNL_last]
      exact mem_stdAt_succ (N_m_succ R)
    exact ⟨fun h => ⟨fun y hy => ((key _).1 (h y hy)).1, fun y hy => ((key _).1 (h y hy)).2⟩,
      fun h y hy => (key _).2 ⟨h.1 y hy, h.2 y hy⟩⟩
end GlobalTheory.LastSteps
