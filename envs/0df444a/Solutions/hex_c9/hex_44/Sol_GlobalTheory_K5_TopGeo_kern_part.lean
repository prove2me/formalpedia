-- Prove2me | solution 1 for GlobalTheory.K5.TopGeo.kern_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:36:15.161936+00:00
-- url     : https://prove2.me/submissions/a777d773-1803-48db-8809-2c9ae27d92e4

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_45.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTopologicalGeneratorTauTowerStatement
import Definitions.hex_b0.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricGaloisDenseTauPowMulFixingQRootsStatement
import Definitions.hex_40.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricH1ZetaSubOneKillsStatement
import Definitions.hex_87.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFiniteLevelApproxOfGeometricInvariantModPoStatement
import Definitions.hex_ac.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerIntegerDecompositionByTauStatement
import Definitions.hex_aa.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricGaloisCoboundaryCongZeroModPrimePowStatement
import Definitions.hex_d3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCocycleTwistedCoboundary
import Theorems.hex_1f.hex_5f.Thm_GlobalTheory_K5_TopGeo_cong_refl
import Theorems.hex_4d.hex_d6.Thm_GlobalTheory_K5_TopGeo_cong_symm
import Theorems.hex_fb.hex_0f.Thm_GlobalTheory_K5_TopGeo_cong_trans
import Theorems.hex_1d.hex_44.Thm_GlobalTheory_K5_TopGeo_cong_add
import Theorems.hex_97.hex_4e.Thm_GlobalTheory_K5_TopGeo_cong_sub
import Theorems.hex_aa.hex_e3.Thm_GlobalTheory_K5_TopGeo_cong_mul_left
import Theorems.hex_63.hex_94.Thm_GlobalTheory_K5_TopGeo_cong_map
import Theorems.hex_03.hex_4f.Thm_GlobalTheory_K5_TopGeo_cong_congr
import Theorems.hex_38.hex_c9.Thm_GlobalTheory_K5_TopGeo_fix_pi
import Theorems.hex_4c.hex_70.Thm_GlobalTheory_K5_TopGeo_isInt_pi
import Theorems.hex_18.hex_e3.Thm_GlobalTheory_K5_TopGeo_p_eq
import Theorems.hex_e9.hex_96.Thm_GlobalTheory_K5_TopGeo_mem_Hi
import Theorems.hex_7e.hex_07.Thm_GlobalTheory_K5_TopGeo_kum_Hi
import Theorems.hex_e5.hex_57.Thm_GlobalTheory_K5_TopGeo_kum_tau
import Theorems.hex_3d.hex_07.Thm_GlobalTheory_K5_TopGeo_L_tau
import Theorems.hex_d8.hex_53.Thm_GlobalTheory_K5_TopGeo_L_inv
import Theorems.hex_13.hex_a8.Thm_GlobalTheory_K5_TopGeo_L_kern
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_63.hex_bb.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_pow
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_a8.hex_eb.Thm_GlobalTheory_K5_Basic_cong_add
import Theorems.hex_8c.hex_2b.Thm_GlobalTheory_K5_Basic_cong_refl
import Theorems.hex_45.hex_ae.Thm_GlobalTheory_K5_Basic_cong_sub
import Theorems.hex_96.hex_bc.Thm_GlobalTheory_K5_Basic_cong_symm
import Theorems.hex_c1.hex_30.Thm_GlobalTheory_K5_Basic_cong_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
open GlobalTheory.K5
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.TopGeo
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.K5.TopGeo
theorem _root_.solution (hp : p ≠ 2) (hΩ : IsClo p Ω) (T : Tower p Ω) (k : ℕ) (hk : 1 ≤ k)
    (κ : Gal p Ω → ZMod (p ^ k)) (hκ : IsKum T k (Ggeo p Ω) (T.qq k) κ)
    (o : Ω) (ho : IsInt p o) (hoG : ∀ g ∈ Ggeo p Ω, g o = o) (x : Ω) (hx : IsInt p x)
    (hxc : ∀ g ∈ Ggeo p Ω, Cong p k (o * ((κ g).val : Ω)) (g x - x)) :
    Cong p k ((p : Ω) ^ 3 * o) 0 := by
  have hπ := isInt_pi (p := p) T
  set π : Ω := T.ζ 1 - 1 with hπdef
  obtain ⟨τ, hτG, hτq⟩ := L_tau p hp Ω hΩ T
  have hxinv : ∀ h ∈ Ggeo p Ω ⊓ ⨅ n, Gn T n, Cong p k (h x) x := by
    intro h hh
    have := cong_add (cong_symm (hxc h (mem_Hi hh).1)) (cong_refl k x)
    exact cong_congr (by ring) (by rw [kum_Hi T hκ hh]; simp) this
  obtain ⟨y, hy, ⟨N, hyN⟩, hyc⟩ := L_inv p hp Ω hΩ T k 1 le_rfl x hx hxinv
  have h1 : Cong p k o (τ x - x) := by
    have := hxc τ hτG
    rwa [kum_tau T hk hκ hτG hτq, mul_one] at this
  have h2 : Cong p k (τ y - y) (π * o) := by
    have e := cong_sub (cong_map τ hyc) hyc
    have e' : τ (π * x) - π * x = π * (τ x - x) := by
      rw [map_mul, hπdef, fix_pi T hτG]; ring
    rw [e'] at e
    exact cong_trans (cong_symm e) (cong_symm (cong_mul_left hπ h1))
  have h3 := L_kern p hp Ω hΩ T τ hτG hτq k N y (π * o) hy hyN
    (fun g hg => by rw [map_mul, hoG g hg, hπdef, fix_pi T hg]) h2
  obtain ⟨r, hr, -, hpr⟩ := p_eq (p := p) T
  have := cong_mul_left ((hr.pow 3).mul (hπ.pow 2)) h3
  exact cong_congr (by rw [hpr]; ring) (by ring) this
end GlobalTheory.K5.TopGeo
