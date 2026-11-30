-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.embN_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:14:19.205792+00:00
-- url     : https://prove2.me/submissions/52aaa8c5-c095-45a1-afbe-fd3c21d80f8f

import Definitions.hex_df.hex_92.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwGen
import Definitions.hex_08.hex_ef.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_RationalPointsLeHolds
import Definitions.hex_af.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_NrmAMemAdForms
import Theorems.hex_59.hex_ff.Thm_Formalism_MainNotions_G_CmpJ_nrm_val_M
import Theorems.hex_9d.hex_33.Thm_P2M_Formalism_MainNotions_G_CmpJ_nrm_val_M__61aca727328d
import Theorems.hex_64.hex_ff.Thm_Formalism_MainNotions_G_CmpJ_atInf_det_unit
import Theorems.hex_33.hex_99.Thm_Formalism_MainNotions_G_CmpJ_embN_apply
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
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  (M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P)
variable {T : ℕ} {bad : Set (HeightOneSpectrum (𝓞 D.host.F))} {i : ℕ} {hi : i ≤ D.R.m} (eY : C.Y i ≃ Fr D i hi)
  {okW : D.what₂.places.Pl → Prop} {Ch : Type} (chOf : C.cls i → Ch)
  {lat : C.cls i → Submodule (𝓞 D.host.E) (Fin (D.R.N i) → D.host.E)}
  (K : ∀ β : Ch, LevelChart D T bad i hi (fun c : {c // chOf c = β} => C.stab i c.1) (fun c => lat c.1))
variable {M eY chOf K}
set_option maxHeartbeats 2000000
namespace Formalism.MainNotions.G.CmpJ
theorem _root_.solution (V : ValuationCompatibleChart M eY okW chOf K) (X : ∀ β, DetTw (K β).lev (embT D) (cTw D i)) (w : D.what₂.places.Pl)
    (hw : okW w) (x : (M.lat i).V) :
    x ∈ M.S i w ↔ ∀ (β : Ch) (cl : {c // chOf c = β}) (B : GL (Fin (D.R.N i)) D.host.E),
      IsLocBasis (D.what₂.places.resChar w) (dualSet (sigD D : D.host.E →+* D.host.E) (gramN D i hi) (lat cl.1)) B →
      ∃ Q ∈ IntSpan D w (M.lam i), ∀ z : Fr D i hi,
        embN M eY chOf K β (X β) x cl z =
          ((X β).ch ((K β).y cl) : ℂ) *
            ((∏ τ, (atInf (embT D) (B⁻¹ : GL (Fin (D.R.N i)) D.host.E).1 τ).det ^ (-(cTw D i))) *
              fnOf (gramC (gramN D i hi) (embT D)) (shiftOf (M.lam i))
                (atInf (embT D) (B⁻¹ : GL (Fin (D.R.N i)) D.host.E).1) Q z) := by
  rw [V.lat w hw x]
  constructor
  · intro h β cl B hB
    obtain ⟨Q, hQ, hz⟩ := h cl.1 B hB
    refine ⟨Q, hQ, fun z => ?_⟩
    exact (embN_apply M eY chOf K β (X β) x cl z).trans
      (nrm_val_M (D.R.N_pos i) _ (gramC (gramN D i hi) (embT D)) (M.lam i) (cTw D i) _ (atInf_det_unit (embT D) B⁻¹) Q z _
        ((hz (eY.symm z)).trans (congrArg _ (eY.apply_symm_apply z))))
  · intro h c B hB
    obtain ⟨Q, hQ, hz⟩ := h (chOf c) ⟨c, rfl⟩ B hB
    refine ⟨Q, hQ, fun z => ?_⟩
    have h1 := (embN_apply M eY chOf K (chOf c) (X (chOf c)) x ⟨c, rfl⟩ (eY z)).symm.trans (hz (eY z))
    have h2 := nrm_val_M' (D.R.N_pos i) _ (Units.ne_zero _) (gramC (gramN D i hi) (embT D)) (M.lam i) (cTw D i) _
      (atInf_det_unit (embT D) B⁻¹) Q (eY z) _ h1
    exact (congrArg (M.emb i x c) (eY.symm_apply_apply z)).symm.trans h2
end Formalism.MainNotions.G.CmpJ
