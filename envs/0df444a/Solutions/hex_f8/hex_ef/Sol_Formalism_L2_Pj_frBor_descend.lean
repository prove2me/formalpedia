-- Prove2me | solution 1 for Formalism.L2.Pj.frBor_descend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:11:37.484165+00:00
-- url     : https://prove2.me/submissions/bd0a55eb-d9e0-4620-87ca-687bf35340b6

import Definitions.hex_07.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenSpecSep
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_62.hex_e8.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenSpecDesc
import Theorems.hex_c7.hex_cb.Thm_Formalism_L2_Pj_srel_exists
import Theorems.hex_8a.hex_ba.Thm_Formalism_L2_Pj_srel_unique
import Theorems.hex_de.hex_04.Thm_Formalism_L2_Pj_srel_bc
import Theorems.hex_f5.hex_ab.Thm_Formalism_L2_Pj_isCombAt_pull
import Theorems.hex_b9.hex_63.Thm_Formalism_L2_Pj_x_eq_of_inj
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace Formalism.L2.Pj
theorem _root_.solution {S T : Type} [CommRing S] [Algebra c.F S] [IsReduced S] [CommRing T] [Algebra c.F T]
    (φ : S →ₐ[c.F] T) (hφ : Function.Injective φ) {y y' : FrPt Xo c S} {z z' : FrPt Xo c T} {t : Ix Dw → Tˣ}
    (hz : FrMap φ y z) (hz' : FrMap φ y' z') (hb : FrBor t z z')
    (hinv : ∀ k, ∃ b : S, φ b = ((t k)⁻¹ : Tˣ)) :
    ∃ tS : Ix Dw → Sˣ, FrBor tS y y' ∧ ∀ k, φ (tS k : S) = t k := by
  classical
  have hx : y'.x = y.x := x_eq_of_inj Xo φ.toRingHom hφ (by rw [y'.x_over, y.x_over])
    (by rw [← hz'.1, ← hz.1]; exact hb.1)
  have hU : ∀ (τ : E →+* ℂ) (i : Fin (Dw.mult τ)), ∃ a : Fin (Dw.mult τ) → S,
      IsCombAt y.x (y.u τ) a (y'.u τ i) ∧ (∀ j, i < j → a j = 0) ∧ φ (a i) = t (some ⟨τ, i⟩) := by
    intro τ i
    obtain ⟨a, ha, -⟩ := y.basis τ (y'.u τ i) (hx ▸ y'.tan τ i) (y'.eig τ i)
    have hp := isCombAt_pull φ.toRingHom hz.1 (hz.2.1 τ) (hz'.2.1 τ i) ha
    obtain ⟨cf, hci, hlow, hc⟩ := hb.2.1 τ i
    obtain ⟨a', -, hu⟩ := z.basis τ (z'.u τ i) (hb.1 ▸ z'.tan τ i) (z'.eig τ i)
    have e : (fun j => φ.toRingHom (a j)) = cf := (hu _ hp).trans (hu _ hc).symm
    refine ⟨a, ha, fun j hj => hφ ?_, ?_⟩
    · rw [map_zero, ← hlow j hj]
      exact congrFun e j
    · rw [← hci]
      exact congrFun e i
  choose a ha hlow hdiag using hU
  obtain ⟨a0, hs0⟩ := srel_exists y y' hx
  have hs1 := srel_bc φ hs0 hz hz' hb.1
  have hs2 : SRel (t none : T) z z' := hb.2.2
  have hd0 : φ a0 = t none := srel_unique hb.1 hs1 hs2
  let d : Ix Dw → S := fun k => match k with
    | none => a0
    | some ⟨τ, i⟩ => a τ i i
  have hd : ∀ k, φ (d k) = t k := by
    rintro (_ | ⟨τ, i⟩)
    · exact hd0
    · exact hdiag τ i
  choose b hb' using hinv
  have hdb : ∀ k, d k * b k = 1 := fun k => hφ (by rw [map_mul, hd, hb', map_one, Units.mul_inv])
  let tS : Ix Dw → Sˣ := fun k => ⟨d k, b k, hdb k, by rw [mul_comm]; exact hdb k⟩
  exact ⟨tS, ⟨hx, fun τ i => ⟨a τ i, rfl, hlow τ i, ha τ i⟩, hs0⟩, hd⟩
end Formalism.L2.Pj
