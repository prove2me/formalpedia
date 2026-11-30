-- Prove2me | solution 1 for GlobalTheory.congr_lact_mem_orbit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:33:08.271367+00:00
-- url     : https://prove2.me/submissions/79356d11-9e3d-45e5-a6b5-7bb7ae537079

import Mathlib
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_4e.hex_98.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnifDom
import Definitions.hex_fe.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainPointBound
import Definitions.hex_29.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsInvariantNatLengthLattice
import Definitions.hex_99.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UniformizationPeriodLatticeChange
import Definitions.hex_6e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DetOfTriangular
import Definitions.hex_c4.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsTangentModuleUniversalGroup
import Definitions.hex_f4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_VerticalDerivativeInCoordinates
import Definitions.hex_a1.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CongruenceActionMemFrameOrbit
import Theorems.hex_71.hex_08.Thm_GlobalTheory_CongrOrbit_frBor_of_eq
import Theorems.hex_bf.hex_02.Thm_GlobalTheory_CongrOrbit_perFr_lact
import Theorems.hex_92.hex_05.Thm_Formalism_L2_Pj_dom_lact
import Theorems.hex_32.hex_9a.Thm_GlobalTheory_FamRigid_ex_eq_of_level_group
import Theorems.hex_e7.hex_49.Thm_GlobalTheory_VerticalDeriv_isDerivAt0_unique
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_88.hex_fd.Thm_GlobalTheory_latMinkowski
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk



set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
open scoped Matrix
open GlobalTheory
open CongrOrbit
namespace GlobalTheory
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (σ : c.F →+* ℂ) (r : ℕ) (U : Formalism.L2.PjFree.Unf Xo c σ r), Formalism.L2.PjFree.IsUnf U → l.A = 1 → ∀ k (γ : GL (Fin r) E), IsUStab (U.X k).Gm (U.X k).Λ γ → (∀ x ∈ (U.X k).Λ, ∃ y ∈ (U.X k).Λ, Matrix.mulVec (γ : Matrix (Fin r) (Fin r) E) x - x = (l.M : E) • y) → ∀ x ∈ (U.X k).dom, ∃ γ' ∈ (U.X k).Γ, ∃ b ∈ Bor (U.X k).Ψ r, lact γ x = rmul (lact γ' x) b := by
  intro E _ _ _ H Dw l Xo c σ r U hU hA k γ hγ hM x hx
  obtain ⟨-, -, -, hfib, -, g, e, F, ik, φ, hEF, hpt⟩ := hU
  have hx' := dom_lact (U.X k) hx hγ
  obtain ⟨P, hP, hPer, hu, hd, -⟩ := hpt k ⟨x, hx⟩
  obtain ⟨P', hP', hPer', hu', hd', -⟩ := hpt k ⟨_, hx'⟩
  let gam := (φ k).trans ((latAut (U.X k).Λ γ hγ.2).trans (φ k).symm)
  have hgam : ∀ a, (φ k (gam a) : Fin r → E) = (γ : Matrix (Fin r) (Fin r) E) *ᵥ (φ k a : Fin r → E) := by
    intro a
    simp only [gam, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rfl
  obtain ⟨-, hpt, hex⟩ := FamRigid.ex_eq_of_level_group latMinkowski E H Dw l Xo _ g _ F (ik k) P P' gam 1
    hPer hPer' (fun a b => by
      have := hEF k (gam a) (gam b)
      rw [hgam, hgam, hγ.1, ← hEF] at this
      exact_mod_cast this)
    (fun a _ => by
      obtain ⟨y, hy, he⟩ := hM _ (φ k a).2
      refine ⟨(φ k).symm ⟨y, hy⟩, (φ k).injective (Subtype.ext ?_)⟩
      rw [hgam, map_add, map_nsmul, LinearEquiv.apply_symm_apply, Submodule.coe_add, ← sub_eq_iff_eq_add', he,
        Nat.cast_smul_eq_nsmul]
      rfl)
    (fun a => ⟨gam a - a, by rw [hA, one_smul]; abel⟩)
    (fun a => by
      funext j
      rw [Matrix.one_mulVec, hP, hP', hgam]
      exact perFr_lact _ _ _ hγ.1 _ _ _)
  simp only [Matrix.one_mulVec] at hex
  obtain ⟨γ', hγ', b, hb, he⟩ := (hfib k k ⟨x, hx⟩ ⟨_, hx'⟩).1 (frBor_of_eq _ _
    (hu'.trans (hpt.symm.trans hu.symm)) (by
      funext τ i
      have h1 := hd' τ i
      simp only [hex] at h1
      exact VerticalDeriv.isDerivAt0_unique h1 (hd τ i)))
  exact ⟨γ', hγ', b, hb, eq_of_heq (Sigma.mk.inj he).2⟩
end GlobalTheory
