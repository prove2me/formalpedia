-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.nrmA_mem_AdForms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T15:29:23.989493+00:00
-- url     : https://prove2.me/submissions/795470f7-7394-44fe-9a2f-dbb86834f602

import Definitions.hex_df.hex_92.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwGen
import Definitions.hex_08.hex_ef.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_RationalPointsLeHolds
import Definitions.hex_af.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_NrmAMemAdForms
import Theorems.hex_83.hex_7f.Thm_Formalism_MainNotions_G_CmpJ_nrmA_mem_AdFun
import Theorems.hex_87.hex_df.Thm_Formalism_MainNotions_G_CmpJ_mem_ValC_shW
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {Tau : Type} [Fintype Tau]
variable {S : StepLevel F E σ J T f bad} {emb : Tau → E →+* ℂ} {c : ℤ}
namespace Formalism.MainNotions.G.CmpJ
theorem _root_.solution (hn : 0 < n) (X : DetTw S emb c) (lam : Tau → DomWeight n)
    (g : UPts σ J (FiniteAdeleRing (𝓞 F) F) → Frames (gramC J emb) → ℂ) :
    nrmA X g ∈ AdForms S emb lam ↔ g ∈ AdForms S emb (fun τ => shW (lam τ) c) := by
  unfold AdForms
  rw [Submodule.mem_inf, Submodule.mem_inf, nrmA_mem_AdFun, Submodule.mem_pi, Submodule.mem_pi]
  refine and_congr Iff.rfl (forall_congr' fun x => forall_congr' fun _ => ?_)
  exact (mem_ValC_shW hn (gramC J emb) lam c (X.ch x : ℂ) (Units.ne_zero _) (g x)).symm
end Formalism.MainNotions.G.CmpJ
