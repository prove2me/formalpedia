-- Prove2me | solution 1 for GlobalTheory.ThK.SoPolSplit.exists_sum_of_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:25:13.696637+00:00
-- url     : https://prove2.me/submissions/b40cb422-feb9-40fb-a596-9a86e2e28810

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_ec.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizedDataTensorDecomposition
import Theorems.hex_0e.hex_e3.Thm_GlobalTheory_ThK_SoPolSplit_pure_smul
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.SoPolSplit
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.ThK.SoPolSplit
theorem _root_.solution {κ : Type} [Fintype κ] (P : SInf F κ → Prop) (Q : (∀ v : Pl F, (κ → Fv F v) → ℂ) → Prop)
    (hP : ∀ (c : ℂ) f, P f → P (c • f)) (S : Set ((κ → AF F) → ℂ))
    (hS : ∀ Φ ∈ S, ∃ f φ, P f ∧ Q φ ∧ Φ = pure f φ) {Φ : (κ → AF F) → ℂ} (h : Φ ∈ Submodule.span ℂ S) :
    ∃ (m : ℕ) (f : Fin m → SInf F κ) (φ : Fin m → ∀ v : Pl F, (κ → Fv F v) → ℂ),
      (∀ i, P (f i) ∧ Q (φ i)) ∧ Φ = ∑ i, pure (f i) (φ i) := by
  obtain ⟨n, c, x, hx⟩ := Submodule.mem_span_set'.1 h
  choose f φ hf hφ hpure using fun i => hS _ (x i).2
  refine ⟨n, fun i => c i • f i, φ, fun i => ⟨hP _ _ (hf i), hφ i⟩, ?_⟩
  rw [← hx]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hpure i, pure_smul]
end GlobalTheory.ThK.SoPolSplit
