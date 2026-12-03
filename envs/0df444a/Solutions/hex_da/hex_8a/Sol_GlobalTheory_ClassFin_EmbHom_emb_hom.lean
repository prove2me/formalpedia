-- Prove2me | solution 1 for GlobalTheory.ClassFin.EmbHom.emb_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:06:03.96577+00:00
-- url     : https://prove2.me/submissions/e3542aa7-9b7c-4872-9e44-9bb2d8f8646f

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_bf.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_GlFreeAlgebraToSpecialLinearEmbInjectiveHom
import Theorems.hex_7f.hex_df.Thm_P2M_GlobalTheory_ClassFin_EmbHom_emb_one__a913554bc9ae
import Theorems.hex_2e.hex_b7.Thm_P2M_GlobalTheory_ClassFin_EmbHom_emb_mul__2a68c93d307a
import Theorems.hex_f6.hex_5f.Thm_P2M_GlobalTheory_ClassFin_EmbHom_emb_det__3b3850df23da
import Theorems.hex_5f.hex_37.Thm_P2M_GlobalTheory_ClassFin_EmbHom_emb_adjugate__360879f993ab
import Theorems.hex_c3.hex_48.Thm_P2M_GlobalTheory_ClassFin_EmbHom_emb_injective__1a9bfe922bf0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin GlobalTheory.ClassFin.EmbHom
variable {R A β κ : Type} [CommRing R] [CommRing A] [Algebra R A] [Fintype β] [DecidableEq β]
  [Fintype κ] [DecidableEq κ] (b : Module.Basis β R A)
namespace GlobalTheory.ClassFin.EmbHom
theorem _root_.solution : ∀ (R A β κ : Type) [CommRing R] [CommRing A] [Algebra R A] [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ] (b : Module.Basis β R A), emb b (1 : GL κ A) = 1 ∧ (∀ g h : GL κ A, emb b (g * h) = emb b g * emb b h) ∧ (∀ g : GL κ A, (emb b g).det = 1 ∧ (emb b g).adjugate = emb b g⁻¹) ∧ Function.Injective (fun g : GL κ A => emb b g) := by
  intro R A β κ _ _ _ _ _ _ _ b
  exact ⟨emb_one' b, emb_mul' b, fun g => ⟨emb_det' b g, emb_adjugate' b g⟩, emb_injective' b⟩
end GlobalTheory.ClassFin.EmbHom
