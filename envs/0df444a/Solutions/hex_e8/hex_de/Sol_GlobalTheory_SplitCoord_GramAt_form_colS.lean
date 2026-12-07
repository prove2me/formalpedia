-- Prove2me | solution 1 for GlobalTheory.SplitCoord.GramAt.form_colS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:34:10.114854+00:00
-- url     : https://prove2.me/submissions/ceadd76e-74bb-4220-b275-06e1f314d7ca

import Mathlib
import Definitions.hex_52.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitHomVal
import Definitions.hex_40.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitBasisGramLocalForm
import Theorems.hex_bc.hex_da.Thm_GlobalTheory_SplitCoord_GramAt_gram_middle_x_eq_zero
import Theorems.hex_8e.hex_9c.Thm_GlobalTheory_SplitCoord_GramAt_mid_y
import Theorems.hex_47.hex_25.Thm_GlobalTheory_SplitCoord_GramAt_mid_mid
import Theorems.hex_95.hex_8b.Thm_GlobalTheory_SplitCoord_GramAt_x_mid
import Theorems.hex_23.hex_c6.Thm_GlobalTheory_SplitCoord_GramAt_y_mid
import Theorems.hex_ef.hex_c0.Thm_GlobalTheory_SplitCoord_GramAt_y_x

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.SplitCoord GlobalTheory.SplitCoord.GramAt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} (hσ : ∀ x, σ (σ x) = x) {B : Base F E} {n m : ℕ} {W : Spc F E n} {W₁ : Spc F E m}
  {H : Plane E n m} {i₀ i₁ : ℕ} (hH : H.IsAdapted σ B W W₁ i₀ i₁) (hJ : ∀ i j, σ (W.J j i) = -W.J i j)
include hH
include hσ hJ
namespace GlobalTheory.SplitCoord.GramAt
theorem _root_.solution : ∀ a b : Ix m, form σ W.J (colS H.x H.y H.ι a) (colS H.x H.y H.ι b) = gamS W₁.J a b
  | ⟨0, _⟩, ⟨0, _⟩ => hH.xx
  | ⟨0, _⟩, ⟨1, j⟩ => x_mid hσ hH hJ (m := m) j
  | ⟨0, _⟩, ⟨2, _⟩ => hH.xy
  | ⟨1, i⟩, ⟨0, _⟩ => gram_middle_x_eq_zero hH (m := m) i
  | ⟨1, i⟩, ⟨1, j⟩ => mid_mid hH (m := m) i j
  | ⟨1, i⟩, ⟨2, _⟩ => mid_y hH (m := m) i
  | ⟨2, _⟩, ⟨0, _⟩ => y_x hσ hH hJ
  | ⟨2, _⟩, ⟨1, j⟩ => y_mid hσ hH hJ (m := m) j
  | ⟨2, _⟩, ⟨2, _⟩ => hH.yy
end GlobalTheory.SplitCoord.GramAt
