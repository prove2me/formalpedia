-- Prove2me | Theorems.hex_1b.hex_d6.Thm_GlobalTheory_SeeSaw_LiftSum_lift_eq
-- name    : GlobalTheory.SeeSaw.LiftSum.lift_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T06:09:06.643802+00:00
-- url     : https://prove2.me/theorems/1bd6ce98-9704-5146-b6e5-313ce686d692
-- title:
--   Lift Sum: lift eq
-- statement:
--   The Lift Sum construction uses the lift eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaLiftsAllChartsEqClassSum.lean#L153-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaLiftsAllChartsEqClassSum.lean#L153-L200

import Mathlib
import Definitions.hex_6c.hex_af.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_OnFramesRdApply
import Definitions.hex_ad.hex_57.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TailRd
import Definitions.hex_00.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockSubstitutionIdentities
import Definitions.hex_db.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsCompactGinfCOfOntoUni
import Definitions.hex_e5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FrameValuesPolynomialDetStableHomogeneous
import Definitions.hex_f4.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeesawScalarFormsLawsOnClassDataStatement
import Definitions.hex_f6.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiniteElementsActFockVectorsThroughDatumStatement
import Definitions.hex_58.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaLiftsAllChartsEqClassSum
import Theorems.hex_b8.hex_d8.Thm_Formalism_FourierDecayAlt_P_B2x8_lift_eq
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_47.hex_83.Thm_Formalism_MainNotions_GL3Theta_lift_eq
import Theorems.hex_b2.hex_db.Thm_GlobalTheory_Core_Rk_MITower_ker
import Theorems.hex_2b.hex_19.Thm_GlobalTheory_SignedHC_InCoset_lift
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.KJInf Formalism.L2.Forms GlobalTheory.SeeSaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.LiftSum
variable {D : D7}
variable {c : Comm D} {ρ : RealD c} {t : Tup c} {A : ClsK ρ t}

theorem GlobalTheory.SeeSaw.LiftSum.lift_eq (hc : c.Is) (hρ : ρ.Is) (ht : t.Is) (hA : A.Is) {j : ℕ} (hj : j + 1 ≤ D.R.m) (hab : ρ.N j ≤ ρ.N (j + 1))
    {ψ} (hψ : ψ ∈ t.Ram j) (α γ a' y P) (ν : Measure (GinfC (c.X j)))
    (hcl : ∀ Φ : GA D (c.X j) → ℂ, Continuous Φ → (∀ γ ∈ GQ (c.X j), ∀ g, Φ (γ * g) = Φ g) →
      (∀ κ ∈ A.U j α, ∀ g, Φ (g * κ) = Φ g) → ∫ g in (c.x j).vol.𝓕, Φ g ∂(c.x j).vol.μ =
        (volLev (c.x j).vol (A.U j α) : ℂ) * ∑ a, ((stabOrd (A.U j α) (A.h j α a) : ℕ) : ℂ)⁻¹ * ∫ k, Φ (A.h j α a * k.1) ∂ν)
    (F : A.cl j α → PY D.what₂.Tau (ρ.N j))
    (hF : ∀ a z, A.val j α ψ a z = GlobalTheory.KJInf.evalAt z.1 (F a) * ∏ τ, (z.1 τ).det ^ (-ρ.sS j τ))
    {g' : GA D (c.X (j + 1))} (hg' : g' ∈ GQ (c.X (j + 1))) (k' : GinfC (c.X (j + 1))) (κ' : A.U (j + 1) γ) :
    (t.ker j α γ).lift c.ψ c.θ (c.x j) (c.x (j + 1)) P (t.rd j α ψ y) (g' * (A.h (j + 1) γ a' * k'.1) * κ'.1) =
      ∑ a, (((A.chi (j + 1) γ κ' : ℂˣ) : ℂ) * t.cK j * (∏ τ, (ρ.r (j + 1) hj k'.1 τ).det ^ (-ρ.sD j τ)) *
        ((stabOrd (A.U j α) (A.h j α a) : ℕ) : ℂ)⁻¹) * ((∏ τ, ((ρ.fr j y).1 τ).det ^ (-ρ.sS j τ)) *
        ∫ k, formAt (A.abelian₂ j α γ a a') (ρ.sc j) (ρ.r (j + 1) hj k'.1)
          (mvZ (fun τ => (ρ.r j (Nat.le_of_succ_le hj) k.1 τ)⁻¹) (fun _ => 1)
            (castP (ρ.hN j (Nat.le_of_succ_le hj)) (ρ.hN (j + 1) hj) P)) *
          GlobalTheory.KJInf.evalAt (fun τ => ρ.r j (Nat.le_of_succ_le hj) k.1 τ * (ρ.fr j y).1 τ) (F a) ∂ν) := by sorry
