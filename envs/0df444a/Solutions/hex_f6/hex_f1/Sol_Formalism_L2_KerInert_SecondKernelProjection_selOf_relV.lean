-- Prove2me | solution 1 for Formalism.L2.KerInert.SecondKernelProjection.selOf_relV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:30:56.247572+00:00
-- url     : https://prove2.me/submissions/599d1a40-523c-48fa-8a08-a05b03c1c205

import Definitions.hex_e0.hex_40.Def_Formalism_LocalToGlobal_InertKernelTheory_ProjRSurj
import Definitions.hex_ed.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelProjection
import Theorems.hex_86.hex_c3.Thm_Formalism_L2_KerInert_SecondKernelProjection_selOf_mem
import Theorems.hex_0e.hex_28.Thm_Formalism_L2_KerInert_SecondKernelProjection_isValV_uniq
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.SecondKernelProjection
open Formalism.MainNotions.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {Tau : Type} [Fintype Tau] {p : ℕ}
  {S : StepLevel F E σ J T f bad} {emb : Tau → E →+* ℂ} {G : GAtP p} {A : LocAt F E n G}
  {pos : (Σ v : Fin G.P.nV, Fin (G.P.n' v)) ≃ Tau}
  {V cls : Type} [AddCommGroup V] [Module ℂ V] {embV : V →ₗ[ℂ] (cls → Frames (gramC J emb) → ℂ)}
  {yc : cls → UPts σ J (FiniteAdeleRing (𝓞 F) F)}
namespace Formalism.L2.KerInert.SecondKernelProjection
theorem _root_.solution (hc : ∀ τ x, emb τ (σ x) = starRingEnd ℂ (emb τ x)) (hi : EvInj emb G A pos (J := J))
    (hp : PtEx S G A yc) {x : V} {i : G.comp} {L : G.P.Tup} {Q : XR G.P ℂ} (hL : G.P.IsLatTup L)
    (h : IsValV S emb G A pos embV yc x i L Q) : selOf (relV S emb G A pos embV yc i L) x = Q :=
  isValV_uniq hc hi hp hL (selOf_mem (relV S emb G A pos embV yc i L) x (Submodule.mem_map.2 ⟨(x, Q), h, rfl⟩)) h
end Formalism.L2.KerInert.SecondKernelProjection
