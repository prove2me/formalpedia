-- Prove2me | solution 1 for GlobalTheory.T.quantum_determinant_anti_homomorphism
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:26:24.734246+00:00
-- url     : https://prove2.me/submissions/3cf1ece2-d411-43d5-8b47-876291d60ffa

import Mathlib
import Definitions.hex_52.hex_06.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantAntiHomomorphism
import Definitions.hex_61.hex_c2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HasCharSub
import Definitions.hex_f3.hex_5f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantAntiHomomorphismStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_42.hex_16.Thm_GlobalTheory_CompanionTheory_RgTransport_qdet_anti
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.J Formalism.REAL ReciprocityTheory.ChartRestriction.DS GlobalTheory.SmGL GlobalTheory.CompanionTheory.RgTransport
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {A B : Type} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] (f : A →ₗ[ℂ] B), f 1 = 1 → (∀ x y, f (x * y) = f y * f x) → ∀ {m : ℕ} (E : Fin m → Fin m → A), GlRel E → ∀ u : ℂ, qdet (fun a b => f (E b a)) u = f (qdet E u) := by
  first | exact @GlobalTheory.CompanionTheory.RgTransport.qdet_anti | exact GlobalTheory.CompanionTheory.RgTransport.qdet_anti | (intros; apply GlobalTheory.CompanionTheory.RgTransport.qdet_anti <;> assumption)
end _root_.GlobalTheory.T
