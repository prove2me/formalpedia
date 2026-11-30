-- Prove2me | solution 1 for GlobalTheory.SW.TensVac.Good.finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:36:10.900766+00:00
-- url     : https://prove2.me/submissions/acd220b5-6c82-45a5-bfe6-c9b9cf77ee68

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_68.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalSchwartzBruhatAlgebraIntegralLinearStatement
import Definitions.hex_99.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsExOfPow
import Definitions.hex_a3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndexStatement
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Theorems.hex_b9.hex_75.Thm_GlobalTheory_SW_TensVac_heisS_fix
import Theorems.hex_ac.hex_56.Thm_GlobalTheory_SW_TensVac_finite_image_of_fg
import Theorems.hex_fe.hex_1c.Thm_GlobalTheory_SW_TensVac_heisG_eq
import Theorems.hex_9d.hex_2c.Thm_GlobalTheory_SW_TensVac_Good_eps_two
import Theorems.hex_c2.hex_5b.Thm_GlobalTheory_SW_TensVac_Good_rho_rho
import Theorems.hex_00.hex_03.Thm_GlobalTheory_SW_Vac_exists_den_fg
import Theorems.hex_07.hex_25.Thm_GlobalTheory_SW_Vac_fg_map
import Theorems.hex_d6.hex_18.Thm_GlobalTheory_SW_Vac_intM_smul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.TensVac
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ}
variable {w : E} {A A' : AddSubgroup (Matrix (Fin n) (Fin r) E)}
variable (idx : Fin g ≃ X.Ψ × Fin r) (hs : IsSympl X bas) (hn : Even n)
include idx hs hn
namespace GlobalTheory.SW.TensVac
namespace Good
theorem _root_.solution (hA : Good X w A) {φ : TF n g} (hφ : IsSB φ) :
    ((fun y => epsW X w y • heisG X bas y φ) '' A).Finite := by
  obtain ⟨R, hR, hlev⟩ := hφ
  obtain ⟨D1, hD1, hD1'⟩ := Vac.exists_den_fg
    (A.map ((AddMonoidHom.fst _ _).comp (crdHom (n := n) hs))) (Vac.fg_map hA.1 _)
  obtain ⟨D2, hD2, hD2'⟩ := Vac.exists_den_fg
    (A.map ((AddMonoidHom.snd _ _).comp (crdHom (n := n) hs))) (Vac.fg_map hA.1 _)
  have hint : ∀ b ∈ A, IntM (((D1 * D2 : ℕ) : ℚ) • (crdHom hs b).1) ∧
      IntM (((D1 * D2 : ℕ) : ℚ) • (crdHom hs b).2) := by
    intro b hb
    have h1 := hD1' _ (AddSubgroup.mem_map_of_mem _ hb)
    have h2 := hD2' _ (AddSubgroup.mem_map_of_mem _ hb)
    constructor
    · have := Vac.intM_smul D2 h1
      rwa [smul_smul, ← Nat.cast_mul, mul_comm D2 D1] at this
    · have := Vac.intM_smul D1 h2
      rwa [smul_smul, ← Nat.cast_mul] at this
  have hc : ∀ x : Matrix (Fin n) (Fin g) ℚ,
      (2 * (R * (D1 * D2))) • x = ((2 * R : ℕ) : ℚ) • (((D1 * D2 : ℕ) : ℚ) • x) := fun x => by
    rw [smul_smul, ← Nat.cast_smul_eq_nsmul ℚ]
    congr 1
    push_cast; ring
  refine finite_image_of_fg hA.1 _ (N := 2 * (R * (D1 * D2))) (by positivity) fun a ha b hb => ?_
  have hNb : (2 * (R * (D1 * D2))) • b ∈ A := AddSubgroup.nsmul_mem _ hb _
  have hfix : epsW X w ((2 * (R * (D1 * D2))) • b) • heisG X bas ((2 * (R * (D1 * D2))) • b) φ = φ := by
    have he : epsW X w ((2 * (R * (D1 * D2))) • b) = 1 := by
      rw [← smul_smul]; exact Good.eps_two hs hA (AddSubgroup.nsmul_mem _ hb _)
    rw [he, one_smul, heisG_eq hs, map_nsmul]
    show heisS ((2 * (R * (D1 * D2))) • (crdHom hs b).1) ((2 * (R * (D1 * D2))) • (crdHom hs b).2) φ = φ
    rw [hc, hc]
    exact heisS_fix hlev (hint b hb).1 (hint b hb).2
  show epsW X w (a + _) • heisG X bas (a + _) φ = epsW X w a • heisG X bas a φ
  rw [← Good.rho_rho idx hs hn hA ha hNb ⟨R, hR, hlev⟩, hfix]
end Good
end GlobalTheory.SW.TensVac
