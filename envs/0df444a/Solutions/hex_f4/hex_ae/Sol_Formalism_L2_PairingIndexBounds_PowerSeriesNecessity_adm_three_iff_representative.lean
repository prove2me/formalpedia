-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.PowerSeriesNecessity.adm_three_iff_representative
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:14:11.139028+00:00
-- url     : https://prove2.me/submissions/3f792db3-b523-4908-bd4c-390c155f8de6

import Definitions.hex_b9.hex_55.Def_Formalism_LocalToGlobal_PairingIndexBounds_PendingAdmissibility_LocalFDerivAdmissibility_RepRed
import Definitions.hex_6c.hex_89.Def_Formalism_LocalToGlobal_PairingIndexBounds_PendingAdmissibility_LocalFDerivAdmissibility_AdmRed
import Theorems.hex_3a.hex_cd.Thm_P2M_Formalism_L2_PairingIndexBounds_PowerSeriesNecessity_hasSubst_coordZA__5dbbe4b64ffe
import Theorems.hex_4f.hex_2f.Thm_Formalism_L2_PairingIndexBounds_PowerSeriesNecessity_applyD_C_mul
import Theorems.hex_fa.hex_b0.Thm_Formalism_L2_PairingIndexBounds_PowerSeriesNecessity_geZ_mul_iff
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_dc.hex_97.Thm_Formalism_L2_G_Pend_delt_spec
import Theorems.hex_4c.hex_e3.Thm_Formalism_L2_G_Pend_hasSubst_invF
import Theorems.hex_99.hex_f6.Thm_Formalism_L2_G_Pend_lsmul_lsmul_inv
import Theorems.hex_38.hex_06.Thm_Formalism_L2_G_Pend_norm_chiN
import Theorems.hex_df.hex_f5.Thm_Formalism_L2_G_Pend_repOf_lat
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
    adm3 D X (pendT X E hfin hst hLT pos F) ↔ Adm3Rep X E hfin pos F := by
  let _ := wittFractionAlgebraCp p
  let _ := algKfC E.toCEmb
  have key : ∀ j (La : X.Lt j) (La' : X.Lt (j + 1)) (φ : Frm X j La La') (I : X.ColCh j) (n : X.FrI j →₀ ℕ),
      MvPolynomial.coeff n (applyD (X.PI j I fun _ => 0) (X.ThZA ℂ_[p] j ((pendT X E hfin hst hLT pos F).ThA j La La' φ))) =
        chiN X ℂ_[p] hfin j La • MvPolynomial.coeff n (applyD (X.PI j I fun _ => 0) (X.ThZA ℂ_[p] j
          (thA ℂ_[p] (frmMove X (delt X hfin j La.1 La.2) (lsmul_lsmul_inv _ _ _).symm φ)
            (thFOf X pos F j (La.1, (X.Lv.lev j La.1).smul (delt X hfin j La.1 La.2)⁻¹ La.2) La')))) := by
    intro j La La' φ I n
    rw [← thA_SA X ℂ_[p] (delt X hfin j La.1 La.2) (lsmul_lsmul_inv _ _ _).symm φ, ← MvPolynomial.coeff_smul,
      ← applyD_C_mul, Sys.ThZA, Sys.ThZA, ← subst_C_mul' (hasSubst_coordZA' X ℂ_[p] j)]
    congr 3
    exact subst_C_mul' (hasSubst_invF ℂ_[p] φ) _ _
  have hn : ∀ j (La : X.Lt j), ‖chiN X ℂ_[p] hfin j La‖ = 1 := fun j La => norm_chiN X E.toCEmb hfin j La
  constructor
  · rintro H j hj ⟨c, L1⟩ h0 La' hL' φ0 I n
    have hL0 : (X.Pj j).IsLatTup L1 := repOf_lat X.Lv hfin j (c, L1) h0
    have hh : L1 = (X.Lv.lev j c).smul (delt X hfin j c L1) ((X.Lv.lev j c).smul (delt X hfin j c L1)⁻¹ L1) :=
      (lsmul_lsmul_inv _ _ _).symm
    have A : ∀ φ' : Frm X j (c, (X.Lv.lev j c).smul (delt X hfin j c L1)⁻¹ L1) La',
        GeZ (MvPolynomial.coeff n (applyD (X.PI j I fun _ => 0) (X.ThZA ℂ_[p] j
          (thA ℂ_[p] φ' (thFOf X pos F j (c, (X.Lv.lev j c).smul (delt X hfin j c L1)⁻¹ L1) La'))))) := by
      intro φ'
      have H1 := H j hj (c, L1) La' hL0 hL' (frmBack X (La := (c, L1)) (delt X hfin j c L1) hh φ') I n
      change GeZ _ at H1
      rw [key, frmMove_frmBack, smul_eq_mul, geZ_mul_iff (hn j (c, L1))] at H1
      exact H1
    obtain ⟨L2, h2, e2⟩ := delt_spec X hfin j c L1 hL0
    have h21 : L2 = L1 := (repOf_ex X.Lv hfin j c L1 hL0).unique ⟨h2, _, e2⟩ ⟨h0, 1, (lsmul_one _ L1).symm⟩
    have e3 : (X.Lv.lev j c).smul (delt X hfin j c L1)⁻¹ L1 = L1 := by
      generalize delt X hfin j c L1 = d at e2 ⊢
      conv_lhs => rw [e2]
      rw [lsmul_inv_lsmul, h21]
    have B : ∀ L3 (_ : (X.Lv.lev j c).smul (delt X hfin j c L1)⁻¹ L1 = L3) (φ' : Frm X j (c, L3) La'),
        GeZ (MvPolynomial.coeff n (applyD (X.PI j I fun _ => 0) (X.ThZA ℂ_[p] j
          (thA ℂ_[p] φ' (thFOf X pos F j (c, L3) La'))))) := by
      intro L3 e
      subst e
      exact A
    exact B L1 e3 φ0
  · intro H j hj La La' hL hL' φ I n
    change GeZ _
    rw [key, smul_eq_mul, geZ_mul_iff (hn j La)]
    obtain ⟨L1, h1, e1⟩ := delt_spec X hfin j La.1 La.2 hL
    have e2 : (X.Lv.lev j La.1).smul (delt X hfin j La.1 La.2)⁻¹ La.2 = L1 := by
      generalize delt X hfin j La.1 La.2 = d at e1 ⊢
      rw [e1, lsmul_inv_lsmul]
    generalize frmMove X (delt X hfin j La.1 La.2) (lsmul_lsmul_inv _ _ _).symm φ = φ0
    revert φ0
    rw [e2]
    intro φ0
    exact H j hj (La.1, L1) h1 La' hL' φ0 I n
end Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
