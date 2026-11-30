-- Prove2me | solution 1 for P2M_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rnd_fillG_eq__1844f2ae31a4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:08:38.771567+00:00
-- url     : https://prove2.me/submissions/2ec9df07-c393-4853-95a0-d9b30f9cc373

import Definitions.hex_95.hex_61.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusNoKernelOfFrobeniusSimilitude
import Definitions.hex_ca.hex_23.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrameTranslate
import Theorems.hex_09.hex_be.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rnd_fillG_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {ι : Type} [Fintype ι]
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (S : StepLevel F E σ J T f bad) (emb : ι → E →+* ℂ)
    (hc : ∀ τ x, emb τ (σ x) = starRingEnd ℂ (emb τ x))
    (x0 : UPts σ J (FiniteAdeleRing (𝓞 F) F)) (hs : RndStabTriv S x0) (h : Frames (gramC J emb) → ℂ)
    (x : UPts σ J (FiniteAdeleRing (𝓞 F) F)) (a : GL (Fin n) E) (ha : a ∈ UJ (σ : E →+* E) J) (k : S.U)
    (hp : x.1 = bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) a * x0.1 * k.1) (y : Frames (gramC J emb)) :
    rndFillG S emb hc x0 h x y = (S.chi k : ℂ) * h (frameTranslate emb hc a⁻¹ ((UJ (σ : E →+* E) J).inv_mem ha) y) :=
  rnd_fillG_eq S emb hc x0 hs h x (⟨a, ha⟩, k) hp y
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
