-- Prove2me | solution 1 for Formalism.L2.Col.vdil_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T17:38:12.038702+00:00
-- url     : https://prove2.me/submissions/d77cc79d-dca0-4217-a345-6279e2ef9ee8

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_04.hex_2f.Def_Formalism_LocalToGlobal_Columns_TiedValDil
import Theorems.hex_23.hex_75.Thm_Formalism_L2_Col_decoOf_mul_dia
import Theorems.hex_cf.hex_03.Thm_Formalism_L2_Col_vdil_dia_comm
import Theorems.hex_d8.hex_bf.Thm_Formalism_L2_Col_decoOf_ptOf
import Theorems.hex_6c.hex_6f.Thm_Formalism_L2_Col_rla_dia_smulH
import Theorems.hex_2c.hex_b6.Thm_Formalism_L2_Col_rlc_rel_of_orbit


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.P Formalism.L2.Forms
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E)) {π : 𝓞 E} (h : BasePi ST π)
  (v : HeightOneSpectrum (𝓞 F))
variable (H : Subgroup (GLG E n SG))
include h
namespace Formalism.L2.Col
theorem _root_.solution (hS : DecoPtSurj hc n ST SG) (c₀ : DiaG E ST) (P : ST) (hov : IsOver v P.1) (hG : v ∉ plUnder F SG) (k : ℤ)
    (c : DiaG E ST) (hcP : ((c P : (𝓞 E ⧸ P.1.asIdeal)ˣ) : 𝓞 E ⧸ P.1.asIdeal) = (k : 𝓞 E ⧸ P.1.asIdeal))
    (hcne : ∀ P' : ST, P' ≠ P → c P' = 1) (d d' : DecoSet E n ST SG) (g₀ : UF E n × H) (hg₀ : g₀ • d' = d.dia c) (δ : UAd hc n)
    (h1 : ∀ v', v' ≠ v → bc (prV (E := E) v') (δ : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) = 1)
    (hL : bc (prV (E := E) v) (δ : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) ∈ stabGL (Formalism.L2.Herm.locL v (baseLb E n ST)))
    (hD : bc (prV (E := E) v) (δ : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) ∈ stabGL (baseDualV hc n ST v))
    (hf : ∀ z : baseDualV hc n ST v, k • fLoc hc n ST v
      ⟨(bc (prV (E := E) v) (δ : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))).1 *ᵥ z.1, (hD z.1).1 z.2⟩ = fLoc hc n ST v z) :
    ∃ (γ : URat hc n) (κ : levU hc n ST SG H), ratHom hc n γ = g₀.1 ∧ levRed hc n ST SG H κ = g₀.2 ∧
      ((ptOfD hc n ST SG c₀ d * δ : UAd hc n) : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) =
        bc (iA F E) (γ : GL (Fin n) E) * (ptOfD hc n ST SG c₀ d' : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) *
          (κ : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))⁻¹ := by
  apply rlc_rel_of_orbit hc n ST SG H g₀
  rw [decoOf_mul_dia hc n ST SG h v P hov hG k c hcP hcne _ δ h1 hL hD hf]
  unfold ptOfD
  rw [decoOf_ptOf hc n ST SG hS, decoOf_ptOf hc n ST SG hS, vdil_dia_comm, ← hg₀]
  exact rla_dia_smulH n ST SG H c₀⁻¹ g₀ d'
end Formalism.L2.Col
