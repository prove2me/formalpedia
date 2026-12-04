-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.PowerSeriesNecessity.adm_two_iff_local_representative
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:59:24.768977+00:00
-- url     : https://prove2.me/submissions/c45f8483-1aed-4b91-8268-098aeb6321b6

import Definitions.hex_b9.hex_55.Def_Formalism_LocalToGlobal_PairingIndexBounds_PendingAdmissibility_LocalFDerivAdmissibility_RepRed
import Definitions.hex_6c.hex_89.Def_Formalism_LocalToGlobal_PairingIndexBounds_PendingAdmissibility_LocalFDerivAdmissibility_AdmRed
import Theorems.hex_e5.hex_e5.Thm_Formalism_L2_PairingIndexBounds_PowerSeriesNecessity_resV_C_mul
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_dc.hex_97.Thm_Formalism_L2_G_Pend_delt_spec
import Theorems.hex_4c.hex_e3.Thm_Formalism_L2_G_Pend_hasSubst_invF
import Theorems.hex_99.hex_f6.Thm_Formalism_L2_G_Pend_lsmul_lsmul_inv
import Theorems.hex_38.hex_06.Thm_Formalism_L2_G_Pend_norm_chiN
import Theorems.hex_df.hex_f5.Thm_Formalism_L2_G_Pend_repOf_lat
import Theorems.hex_de.hex_09.Thm_Formalism_L2_PairingIndexBounds_PowerSeriesNecessity_K1gen_C_mul
import Theorems.hex_19.hex_0f.Thm_Formalism_L2_PairingIndexBounds_PowerSeriesNecessity_K1gen_C_mul_iff
import Theorems.hex_7e.hex_03.Thm_Formalism_L2_PairingIndexBounds_PowerSeriesNecessity_frmMove_frmBack
import Theorems.hex_cf.hex_e2.Thm_Formalism_L2_PairingIndexBounds_PowerSeriesNecessity_thA_SA
import Theorems.hex_db.hex_24.Thm_P2M_Formalism_L2_PairingIndexBounds_PowerSeriesNecessity_subst_C_mul__3d7fdfd9f409


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
theorem _root_.solution (D : Formalism.BasicNotions.D7) (X : Sys p) [IsFractionRing X.G.O X.G.Kf] (E : CEmbC X.G)
    (hfin : ∀ j c, (X.Lv.lev j c).FinClasses) (hst : FinStab X.Lv) {g : Formalism.MainNotions.GL3Theta.G1 p} (hLT : LTIso g) {T : Type}
    (pos : (Σ v : X.Pl, Fin (X.G.P.n' v)) ≃ T)
    (F : ∀ j, X.Lt j → X.Lt (j + 1) → MvPowerSeries (T × Fin ((X.Pj (j + 1)).m + 1) × Fin ((X.Pj j).m + 1)) ℂ_[p]) :
    adm2 D X (pendT X E hfin hst hLT pos F) ↔ LocalRepresentativeCondition X E hfin (beLT hLT) pos F := by
  let _ := wittFractionAlgebraCp p
  let _ := algKfC E.toCEmb
  have key : ∀ v j (La : X.Lt j) (La' : X.Lt (j + 1)) (φ : Frm X j La La'),
      (pendT X E hfin hst hLT pos F).ThV v j La La' φ = MvPowerSeries.C (chiN X ℂ_[p] hfin j La) *
        resV (Sum.map (fun e => (⟨v, e⟩ : X.EA j)) (fun e => (⟨v, e⟩ : X.EA j)))
          (thA ℂ_[p] (frmMove X (delt X hfin j La.1 La.2) (lsmul_lsmul_inv _ _ _).symm φ)
            (thFOf X pos F j (La.1, (X.Lv.lev j La.1).smul (delt X hfin j La.1 La.2)⁻¹ La.2) La')) := by
    intro v j La La' φ
    rw [← thA_SA X ℂ_[p] (delt X hfin j La.1 La.2) (lsmul_lsmul_inv _ _ _).symm φ, ← resV_C_mul]
    show resV _ ((pendT X E hfin hst hLT pos F).ThA j La La' φ) = _
    congr 1
    exact subst_C_mul' (hasSubst_invF ℂ_[p] φ) _ _
  have hn : ∀ j (La : X.Lt j), ‖chiN X ℂ_[p] hfin j La‖ = 1 := fun j La => norm_chiN X E.toCEmb hfin j La
  have hu : ∀ j (La : X.Lt j), chiN X ℂ_[p] hfin j La ∈ OcC p ∧ (chiN X ℂ_[p] hfin j La)⁻¹ ∈ OcC p ∧
      chiN X ℂ_[p] hfin j La ≠ 0 := fun j La =>
    ⟨show ‖_‖ ≤ 1 by rw [hn], show ‖_‖ ≤ 1 by rw [norm_inv, hn, inv_one],
      fun h0 => by have := hn j La; rw [h0, norm_zero] at this; exact zero_ne_one this⟩
  constructor
  · rintro H v j hj ⟨c, L1⟩ h0 La' hL' φ0
    have hL0 : (X.Pj j).IsLatTup L1 := repOf_lat X.Lv hfin j (c, L1) h0
    have hh : L1 = (X.Lv.lev j c).smul (delt X hfin j c L1) ((X.Lv.lev j c).smul (delt X hfin j c L1)⁻¹ L1) :=
      (lsmul_lsmul_inv _ _ _).symm
    have A : ∀ φ' : Frm X j (c, (X.Lv.lev j c).smul (delt X hfin j c L1)⁻¹ L1) La',
        ExtensionLocalCondition p ℂ_[p] (OcC p) (beLT hLT) (resV (Sum.map (fun e => (⟨v, e⟩ : X.EA j)) (fun e => (⟨v, e⟩ : X.EA j)))
          (thA ℂ_[p] φ' (thFOf X pos F j (c, (X.Lv.lev j c).smul (delt X hfin j c L1)⁻¹ L1) La'))) := by
      intro φ'
      have H1 := H v j hj (c, L1) La' hL0 hL' (frmBack X (La := (c, L1)) (delt X hfin j c L1) hh φ')
      change ExtensionLocalCondition p ℂ_[p] (OcC p) (beLT hLT) ((pendT X E hfin hst hLT pos F).ThV v j (c, L1) La' _) at H1
      rw [key, frmMove_frmBack] at H1
      obtain ⟨hc, hc', hc0⟩ := hu j (c, L1)
      exact (K1gen_C_mul_iff (ι := Eidx _ _ _) hc hc' hc0).1 H1
    obtain ⟨L2, h2, e2⟩ := delt_spec X hfin j c L1 hL0
    have h21 : L2 = L1 := (repOf_ex X.Lv hfin j c L1 hL0).unique ⟨h2, _, e2⟩ ⟨h0, 1, (lsmul_one _ L1).symm⟩
    have e3 : (X.Lv.lev j c).smul (delt X hfin j c L1)⁻¹ L1 = L1 := by
      generalize delt X hfin j c L1 = d at e2 ⊢
      conv_lhs => rw [e2]
      rw [lsmul_inv_lsmul, h21]
    have B : ∀ L3 (_ : (X.Lv.lev j c).smul (delt X hfin j c L1)⁻¹ L1 = L3) (φ' : Frm X j (c, L3) La'),
        ExtensionLocalCondition p ℂ_[p] (OcC p) (beLT hLT) (resV (Sum.map (fun e => (⟨v, e⟩ : X.EA j)) (fun e => (⟨v, e⟩ : X.EA j)))
          (thA ℂ_[p] φ' (thFOf X pos F j (c, L3) La'))) := by
      intro L3 e
      subst e
      exact A
    exact B L1 e3 φ0
  · intro H v j hj La La' hL hL' φ
    change ExtensionLocalCondition p ℂ_[p] (OcC p) (beLT hLT) ((pendT X E hfin hst hLT pos F).ThV v j La La' φ)
    rw [key]
    obtain ⟨hc, -, -⟩ := hu j La
    refine K1gen_C_mul (ι := Eidx _ _ _) hc ?_
    obtain ⟨L1, h1, e1⟩ := delt_spec X hfin j La.1 La.2 hL
    have e2 : (X.Lv.lev j La.1).smul (delt X hfin j La.1 La.2)⁻¹ La.2 = L1 := by
      generalize delt X hfin j La.1 La.2 = d at e1 ⊢
      rw [e1, lsmul_inv_lsmul]
    generalize frmMove X (delt X hfin j La.1 La.2) (lsmul_lsmul_inv _ _ _).symm φ = φ0
    revert φ0
    rw [e2]
    intro φ0
    exact H v j hj (La.1, L1) h1 La' hL' φ0
end Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
