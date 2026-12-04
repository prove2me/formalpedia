-- Prove2me | solution 1 for GlobalTheory.GO.spKer_colTo_eq_colCpl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:18:08.716675+00:00
-- url     : https://prove2.me/submissions/63093779-d257-4c75-972e-4b79e7be04f8

import Mathlib
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TrueWtAddSSNonneg
import Definitions.hex_5a.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumFibreEqSumOrbits
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_2f.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SpKerColToEqColCpl
import Theorems.hex_58.hex_7f.Thm_GlobalTheory_GO_spKer_colTo_top
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_ff.hex_e3.Thm_GlobalTheory_GO_cpl_op_eq_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GO
open NumberField Formalism.L2.Col Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker
variable {K : Type} [Field K] [NumberField K] [StarRing K]
attribute [instance] MemOn.grpG MemOn.actD
namespace GlobalTheory.GO
theorem _root_.solution {F : ℕ → GFam K} {n m : ℕ} (hm : m = n + 2) (hF : ∀ i, (F i).Ok) {b : (F (n + 1)).β}
    {Y : Cpl ((F (n + 1)).mem b)} {T : MemOn (F m)} (kk : KerFam F)
    (k1 : ∀ al : (F n).β, ClsKer ((F n).mem al) (MemOn.pairs (F (n + 1)) b Y).gsd) (k2 : ClsKer (MemOn.pairs (F (n + 1)) b Y).gsd T.gsd)
    (hS : ∀ i, (spFam F n m (MemOn.pairs (F (n + 1)) b Y) T i).Ok) {S₁ : GSD K}
    (A : ∀ al : (F n).β, CplKer ((F n).mem al) ((F (n + 1)).mem b) S₁ Y) (til : S₁.D → T.D) (e : (F m).V →ₗ[K] S₁.V)
    (h1 : ∀ al d₀ (d : Y.Pts), (A al).k1 d₀ d.1.1 d.1.2 = (k1 al).k d₀ d)
    (h2 : ∀ al (d : Y.Pts) d₁, (A al).k2 d.1.1 d.1.2 d₁ = e ∘ₗ k2.k d (til d₁)) (φ : (F 0).Forms) (h : m = m) (d₁ : S₁.D) :
    e (((spKer kk k1 k2).colTo hS m (spIn n m _ T 0 φ) (.top h)).1 (til d₁)) = (colCpl kk hF n A (hF (n + 1) b) φ).1 d₁ := by
  have hC := cplGSD_ok Y (hF (n + 1) b)
  rw [spKer_colTo_top kk k1 k2 hm hF hC φ h, map_sum]
  show _ = ((∑ al : (F n).β, (((A al).comp (hF (n + 1) b) ((F (n + 1)).mem b).outSec).op (hF n al)) ∘ₗ (LinearMap.proj al))
    (kk.colTo hF n φ)).1 d₁
  rw [LinearMap.sum_apply, Submodule.coe_sum, Submodule.coe_sum, Finset.sum_apply, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun al _ => ?_
  obtain ⟨h', l1, l2, e1, e2, e3⟩ := cpl_op_eq_comp (A al) (hF n al) (hF (n + 1) b)
  have e4 : l1 = k1 al := by
    obtain ⟨a, ha⟩ := l1
    have : a = (k1 al).k := funext fun d₀ => funext fun d => (e1 d₀ d).trans (h1 al d₀ d)
    subst this
    rfl
  rw [LinearMap.comp_apply, e3, e4]
  show e (k2.appOf hC _ _ (til d₁)) = l2.appOf hC _ _ d₁
  unfold ClsKer.appOf
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, e2, h2]
  rfl
end GlobalTheory.GO
