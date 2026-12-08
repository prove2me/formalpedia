-- Prove2me | solution 1 for Formalism.L2.Col.adOf_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T17:07:17.940186+00:00
-- url     : https://prove2.me/submissions/1485be0b-1231-48f0-8a72-4504fde23569

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_8c.hex_ea.Def_Formalism_LocalToGlobal_Columns_TiedValFi
import Theorems.hex_c1.hex_51.Thm_Formalism_L2_Col_vfi_ufGL_ratHom
import Theorems.hex_20.hex_d9.Thm_Formalism_L2_Col_vfi_frMul_of_isTr
import Theorems.hex_c9.hex_8e.Thm_Formalism_L2_Col_vfi_decoOfD_sm
import Theorems.hex_2c.hex_f7.Thm_Formalism_L2_Col_vfi_typ
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_5f.hex_e1.Thm_Formalism_L2_Col_evV_mem_ValC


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
variable {L}
namespace Formalism.L2.Col
theorem _root_.solution (hL : IsLevOf hc σ₀ Λ L (ST := ST)) (φ : (formGSD (roundPk X lam Lf) Λ).EqFun) :
    adOf hc σ₀ hσ lam Lf Λ c₀ φ ∈ AdForms L (embAt σ₀ X.emb) lam := by
  refine ⟨?_, fun x _ => evV_mem_ValC X.emb 1 lam σ₀ _⟩
  intro γ hγ x x' κ hx y y' hy
  have hκ : κ.1 ∈ levU hc n ST SG Λ.grp := hL.U_eq ▸ κ.2
  have e := vfi_decoOfD_sm hc Λ c₀ ⟨γ, hγ⟩ ⟨κ.1, hκ⟩ x
  have e2 : decoOfD n ST SG c₀ x'.1 = ((ratHom hc n ⟨γ, hγ⟩, levRed hc n ST SG Λ.grp (⟨κ.1, hκ⟩ : levU hc n ST SG Λ.grp)⁻¹) :
      UF X.E n × Λ.grp) • decoOfD n ST SG c₀ x.1 := by
    rw [hx]; exact e
  show (roundEv σ₀ hσ lam Lf Λ).ev ((φ : DecoSet X.E n ST SG → _) (decoOfD n ST SG c₀ x'.1)) y = _
  rw [e2]
  have e3 := φ.2 ((ratHom hc n ⟨γ, hγ⟩, levRed hc n ST SG Λ.grp (⟨κ.1, hκ⟩ : levU hc n ST SG Λ.grp)⁻¹) : UF X.E n × Λ.grp)
    (decoOfD n ST SG c₀ x.1)
  rw [e3, ← (roundEv σ₀ hσ lam Lf Λ).tr_ev, hL.chi_eq κ hκ, vfi_typ]
  show σ₀ _ • (roundEv σ₀ hσ lam Lf Λ).ev _ (frMul σ₀ (ufGL X.E n (ratHom hc n ⟨γ, hγ⟩))⁻¹ y) = _
  rw [vfi_ufGL_ratHom, vfi_frMul_of_isTr σ₀ γ y y' hy]
  rfl
end Formalism.L2.Col
