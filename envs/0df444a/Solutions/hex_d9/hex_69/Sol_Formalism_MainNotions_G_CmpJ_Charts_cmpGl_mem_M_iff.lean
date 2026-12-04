-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.Charts.cmpGl_mem_M_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:04:41.09354+00:00
-- url     : https://prove2.me/submissions/dbd7e398-1088-4644-931d-2191b069f6be

import Definitions.hex_b7.hex_74.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CmpCMemMIff
import Definitions.hex_50.hex_9a.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CompFintype
import Definitions.hex_f9.hex_07.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IsUnitDetBlockPreimage
import Definitions.hex_f2.hex_e8.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_CmpGlMemMIff
import Theorems.hex_38.hex_95.Thm_Formalism_MainNotions_G_CmpJ_Charts_cmpGl_eC
import Theorems.hex_ca.hex_8e.Thm_Formalism_MainNotions_G_CmpJ_Charts_mem_M_iff
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_9f.hex_63.Thm_Formalism_L2_G_Cmp_cmpC_mem_M_iff
import Theorems.hex_6f.hex_4a.Thm_Formalism_L2_G_evInj_pf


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
open Formalism.MainNotions.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : ℕ} {Tau : Type} [Fintype Tau] {LL : Type} [Field LL] {p : ℕ}
attribute [instance] Charts.fin
variable {σ : E →ₐ[F] E} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {emb : Tau → E →+* ℂ} {embLL : LL →+* ℂ} {G : GAtP p} {V : Type} [AddCommGroup V] [Module LL V]
open Formalism.MainNotions.G.CmpJ.Charts
variable (X : Charts σ J T f bad emb embLL G V) (e : LL →+* G.Kf) (pos : (Σ v : Fin G.P.nV, Fin (G.P.n' v)) ≃ Tau)
variable {X e pos}
namespace Formalism.MainNotions.G.CmpJ.Charts
theorem _root_.solution (tE : Tau → E →+* LL) (htE : ∀ τ x, embLL (tE τ x) = emb τ x)
    (hc : ∀ τ x, emb τ (σ x) = starRingEnd ℂ (emb τ x)) (H : ∀ β, X.Hyp e pos tE β)
    (IntAt : ∀ β, V → X.cls β → Prop)
    (hloc : ∀ β, ValIntAt (X.S β) emb embLL (X.gat β) e (X.A β) pos (X.embV β) (X.yc β) (IntAt β)) (x : V) :
    X.cmpGl e pos x ∈ G.M ↔ ∀ β c, IntAt β x c := by
  rw [X.mem_M_iff]
  refine forall_congr' fun β => ?_
  have h1 : (fun a : X.cmpt β => X.cmpGl e pos x (X.eC ⟨β, a⟩)) =
      cmpC (X.S β) emb embLL (X.gat β) e (X.A β) pos (X.embV β) (X.yc β) x := by
    funext a L
    exact X.cmpGl_eC e pos x β a L
  rw [h1]
  exact cmpC_mem_M_iff tE htE hc (H β).std (H β).actB (H β).ex (H β).pos_emb (H β).chi
    (Formalism.L2.G.evInj_pf emb (X.gat β) (X.A β) pos) (H β).ptEx (H β).ptAll (H β).gamU (H β).away (IntAt β) (hloc β) x
end Formalism.MainNotions.G.CmpJ.Charts
