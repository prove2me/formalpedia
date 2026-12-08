-- Prove2me | solution 1 for Formalism.L2.Col.vfi_decoOfD_sm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T06:38:51.775297+00:00
-- url     : https://prove2.me/submissions/531f11f1-eb5a-42d2-b853-b2321838db06

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_8c.hex_ea.Def_Formalism_LocalToGlobal_Columns_TiedValFi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
variable {X : Fields} {n : ℕ} [NeZero n] {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
  (hc : CMData X.F X.E) (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x))
  (lam : X.Tau → DomWeight n) (Lf : DecoSet X.E n ST SG → Submodule (𝓞 X.E) (Sp X.E n)) (Λ : LevFam X.E X.K n SG)
  (c₀ : DiaG X.E ST) {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 X.F))}
  (L : StepLevel X.F X.E hc.sig (1 : Matrix (Fin n) (Fin n) X.E) T f bad)
namespace Formalism.L2.Col
theorem _root_.solution (γ : URat hc n) (κ : levU hc n ST SG Λ.grp) (x : UAd hc n) :
    decoOfD n ST SG c₀ (bc (iA X.F X.E) (γ : GL (Fin n) X.E) * (x : GL (Fin n) (X.E ⊗[X.F] Formalism.L2.Herm.Af X.F)) *
        (κ : GL (Fin n) (X.E ⊗[X.F] Formalism.L2.Herm.Af X.F))) =
      ((ratHom hc n γ, levRed hc n ST SG Λ.grp κ⁻¹) : UF X.E n × Λ.grp) •
        decoOfD n ST SG c₀ (x : GL (Fin n) (X.E ⊗[X.F] Formalism.L2.Herm.Af X.F)) := by
  have h := rlc_decoOf_sm hc n ST SG Λ.grp γ κ⁻¹ x
  rw [Subgroup.coe_inv, inv_inv] at h
  unfold decoOfD
  rw [h]
  rfl
end Formalism.L2.Col
