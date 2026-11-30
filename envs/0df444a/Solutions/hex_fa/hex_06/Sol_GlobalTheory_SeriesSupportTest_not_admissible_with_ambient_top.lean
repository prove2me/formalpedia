-- Prove2me | solution 1 for GlobalTheory.SeriesSupportTest.not_admissible_with_ambient_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:18:50.484549+00:00
-- url     : https://prove2.me/submissions/46aadece-0e9c-4a61-a398-ea197fb44f45

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_40.hex_1a.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_NotFiniteIntegralClosure
import Definitions.hex_b9.hex_97.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_NotAdmissibleWithAmbientTop
import Theorems.hex_65.hex_db.Thm_GlobalTheory_SeriesSupportTest_exists_onAmb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SeriesSupportTest
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Polynomial
namespace GlobalTheory.SeriesSupportTest
theorem _root_.solution (D : D7) (μ) (F : D.what₂.Amb μ) (h0 : F ≠ 0) (σ σ' : D.ntypes.Par)
    (k : Fin 2) (v : D.nd.PlG k)
    (hne : dualLab D k (D.ntypes.labPar k σ v) ≠ dualLab D k (D.ntypes.labPar k σ' v)) :
    ¬ adm3 (GlobalTheory.GoodProjectorTest.withAmb D fun _ _ => ⊤) := by
  intro hA
  obtain ⟨f, hf⟩ := exists_onAmb D μ k v F h0
  have hT : F ∈ (⊤ : Submodule ℂ (D.what₂.Amb μ)) := Submodule.mem_top
  have e1 := hA.2.2 μ σ k v f F hT hf
  have e2 := hA.2.2 μ σ' k v f F hT hf
  exact hne (e1.symm.trans e2)
end GlobalTheory.SeriesSupportTest
