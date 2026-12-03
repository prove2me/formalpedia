-- Prove2me | solution 1 for Formalism.L2.G.Cmp.gPos_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:29:20.854151+00:00
-- url     : https://prove2.me/submissions/c262383c-e8f8-461d-a58d-a7f2cdde4d9d

import Definitions.hex_2a.hex_37.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ValRat
import Definitions.hex_cb.hex_33.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CastGLSymmBc
import Theorems.hex_5f.hex_fc.Thm_Formalism_L2_G_Cmp_castGL_symm_bc
import Theorems.hex_2f.hex_22.Thm_Formalism_L2_G_Cmp_tPos_apply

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
  {Tau : Type} [Fintype Tau] {LL : Type} [Field LL] {p : ℕ} {G : GAtP p}
namespace Formalism.L2.G.Cmp
theorem _root_.solution (A : LocAt F E n G) (tE : Tau → E →+* LL) (pos : (Σ v : Fin G.P.nV, Fin (G.P.n' v)) ≃ Tau)
    (e : LL →+* G.Kf) (hA : A.ActB)
    (hpos : ∀ v (s : Fin (G.P.n' v)) (x : E),
      e (tE (pos ⟨v, s⟩) (if Even s.val then x else σ x)) = G.P.ι v ((G.P.σ v ^ s.val) (A.iw v x)))
    (i : G.comp) (γ : (G.lev i).Γ) (v : Fin G.P.nV) (s : Fin (G.P.n' v)) :
    gPosGL G.P v s ((G.lev i).act v γ) = Matrix.GeneralLinearGroup.map e (blkLL A σ tE pos (A.gamI i γ) v s) := by
  have h1 : (G.lev i).act v γ = bc (A.iw v) ((castGL A.rk E).symm (A.B⁻¹ * A.gamI i γ * A.B)) := by
    rw [← castGL_symm_bc, ← hA i v γ, MulEquiv.symm_apply_apply]
  rw [h1]
  apply Units.ext
  ext a b
  show G.P.ι v ((G.P.σ v ^ s.val) (A.iw v _)) = e (tPos σ tE pos v s _)
  rw [tPos_apply, hpos]
end Formalism.L2.G.Cmp
