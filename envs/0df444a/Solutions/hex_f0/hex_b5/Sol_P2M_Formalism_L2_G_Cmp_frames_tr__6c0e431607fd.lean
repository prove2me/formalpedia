-- Prove2me | solution 1 for P2M_Formalism_L2_G_Cmp_frames_tr__6c0e431607fd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:04:09.860075+00:00
-- url     : https://prove2.me/submissions/e4c92a73-9ace-4f4b-9abb-87dc68ff9ebf

import Definitions.hex_f7.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ValUniqOf
import Definitions.hex_0f.hex_ae.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_YvRatOfValRat
import Definitions.hex_a7.hex_91.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_FramesTr
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {Tau : Type} [Fintype Tau] {LL : Type} [Field LL] {p : ℕ}
namespace Formalism.L2.G.Cmp
theorem _root_.solution (emb : Tau → E →+* ℂ) (hc : ∀ τ x, emb τ (σ x) = starRingEnd ℂ (emb τ x)) (γ : GL (Fin n) E)
    (hγ : γ ∈ UJ (σ : E →+* E) J) (z' : Frames (gramC J emb)) : ∃ z : Frames (gramC J emb), IsTr (atInf emb γ) z' z := by
  refine ⟨Subtype.mk (fun τ => atInf emb (γ : Matrix (Fin n) (Fin n) E) τ * z'.1 τ) (fun τ => ?_), fun τ => rfl⟩
  rw [Matrix.det_mul]
  refine IsUnit.mul ?_ (z'.2 τ)
  have hdet : (atInf emb (γ : Matrix (Fin n) (Fin n) E) τ).det = emb τ (γ : Matrix (Fin n) (Fin n) E).det := by
    rw [RingHom.map_det]; rfl
  rw [hdet]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp γ.isUnit).map (emb τ)
end Formalism.L2.G.Cmp
