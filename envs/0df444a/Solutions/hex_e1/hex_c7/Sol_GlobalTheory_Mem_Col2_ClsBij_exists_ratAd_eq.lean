-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.ClsBij.exists_ratAd_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T06:40:40.972643+00:00
-- url     : https://prove2.me/submissions/bfcd1155-c16b-4948-838b-8d195c2678b4

import Mathlib
import Definitions.hex_31.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NeZeroTop
import Definitions.hex_1a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPointOfRationalUnitaryAdelicMul
import Definitions.hex_9f.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianFormLastCoordinateUniformizerVectorSelf
import Definitions.hex_0a.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DecoratedPointClassesBijectiveDoubleCosets
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_c1.hex_cb.Thm_GlobalTheory_Mem_Col2_RatMove_ufGL_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TopCh GlobalTheory.Mem.ColAd Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.ClsBij
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.Mem.Col2.ClsBij
theorem _root_.solution (hc : CMData F E) {g : GL (Fin n) (AfE F E)}
    (hg : g ∈ ratPts hc.sig (1 : Matrix (Fin n) (Fin n) E) (FiniteAdeleRing (𝓞 F) F)) :
    ∃ γ : UF E n, ratAd F γ = g := by
  obtain ⟨r, hr, rfl⟩ := hg
  refine ⟨ratEquiv hc n ⟨r, hr⟩, ?_⟩
  show Formalism.UG.bc _ (ufGL E n _) = _
  rw [GlobalTheory.Mem.Col2.RatMove.ufGL_eq hc, MulEquiv.symm_apply_apply]
end GlobalTheory.Mem.Col2.ClsBij
