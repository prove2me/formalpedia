-- Prove2me | solution 1 for GlobalTheory.LeviK.latHat_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:18:13.963529+00:00
-- url     : https://prove2.me/submissions/a1140b7e-b428-4f38-9255-3327240abb6f

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_13.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviMaximalCompactExists
import Theorems.hex_8b.hex_52.Thm_GlobalTheory_LeviK_incM_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
noncomputable section
open GlobalTheory GlobalTheory.LeviK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {a b : ℕ}
namespace GlobalTheory.LeviK
theorem _root_.solution {X : Spc F E a} {Y : Spc F E b} (A : Matrix (Fin b) (Fin a) E) (hA : ∀ x ∈ X.L, A *ᵥ x ∈ Y.L) :
    ∀ z ∈ latHat X, incM F A *ᵥ z ∈ latHat Y := by
  intro z hz
  have : latHat X ≤ (latHat Y).comap (Matrix.mulVecLin (incM F A)).toAddMonoidHom := by
    refine AddSubgroup.closure_le _ |>.2 ?_
    rintro _ ⟨c, hc1, hc2, x, hx, rfl⟩
    show incM F A *ᵥ (c • incV F x) ∈ latHat Y
    rw [Matrix.mulVec_smul, incM_mulVec]
    exact AddSubgroup.subset_closure ⟨c, hc1, hc2, _, hA x hx, rfl⟩
  exact this hz
end GlobalTheory.LeviK
