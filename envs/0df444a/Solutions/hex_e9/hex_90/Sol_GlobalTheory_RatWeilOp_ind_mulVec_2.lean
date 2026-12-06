-- Prove2me | solution 2 for GlobalTheory.RatWeilOp.ind_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T19:44:54.649933+00:00
-- url     : https://prove2.me/submissions/5231a7f1-605c-4f32-97e6-5cda20333f3b

import Mathlib
import Definitions.hex_5d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActFromBlocks
import Definitions.hex_3a.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasRationalWeilOperatorLeviBlock
import Theorems.hex_eb.hex_9c.Thm_GlobalTheory_RatWeilOp_mulVec_mem_integers
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix GlobalTheory.VacAny
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RatWeilOp
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.RatWeilOp
variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.RatWeilOp
theorem _root_.solution (v : Pl F) (M N : Matrix κ κ (Fv F v)) (hNM : N * M = 1)
    (hM : ∀ i j, M i j ∈ v.adicCompletionIntegers F) (hN : ∀ i j, N i j ∈ v.adicCompletionIntegers F) (x : κ → Fv F v) :
    ind κ v (M *ᵥ x) = ind κ v x := by
  have key : (∀ i, (M *ᵥ x) i ∈ v.adicCompletionIntegers F) ↔ ∀ i, x i ∈ v.adicCompletionIntegers F := by
    refine ⟨fun hx => ?_, mulVec_mem_integers v M hM x⟩
    have e : x = N *ᵥ (M *ᵥ x) := by rw [Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec]
    rw [e]
    exact mulVec_mem_integers v N hN _ hx
  unfold ind
  by_cases hx : ∀ i, x i ∈ v.adicCompletionIntegers F
  · have hx' := (key.2 hx)
    rw [Set.indicator_of_mem (show M *ᵥ x ∈ {y : κ → Fv F v | ∀ i, y i ∈ v.adicCompletionIntegers F} from hx'),
      Set.indicator_of_mem (show x ∈ {y : κ → Fv F v | ∀ i, y i ∈ v.adicCompletionIntegers F} from hx)]
    rfl
  · have hx' : ¬ ∀ i, (M *ᵥ x) i ∈ v.adicCompletionIntegers F := fun h' => hx (key.1 h')
    rw [Set.indicator_of_notMem (show M *ᵥ x ∉ {y : κ → Fv F v | ∀ i, y i ∈ v.adicCompletionIntegers F} from hx'),
      Set.indicator_of_notMem (show x ∉ {y : κ → Fv F v | ∀ i, y i ∈ v.adicCompletionIntegers F} from hx)]
end GlobalTheory.RatWeilOp
