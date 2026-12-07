-- Prove2me | solution 2 for GlobalTheory.GeoLevel.exists_induces
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:12:48.574951+00:00
-- url     : https://prove2.me/submissions/f81d4e26-73e0-415e-9119-4beb8fb41abf

import Mathlib
import Definitions.hex_39.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPinnedOfIsUnf
import Definitions.hex_ed.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelGroupLiftExistsStatement
import Definitions.hex_7b.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelLiftFiniteCongruenceStatement
import Definitions.hex_08.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCongruenceEndomorphismStatement
import Definitions.hex_d5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongruenceLatticeFractionalMultipleAgree
import Definitions.hex_91.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedLatticeMapRadical
import Theorems.hex_1f.hex_9d.Thm_GlobalTheory_GeoLevel_isLift_inv_mul
import Theorems.hex_fd.hex_f0.Thm_GlobalTheory_GeoLevel_cong_latG_of_finCong
import Theorems.hex_83.hex_3e.Thm_Formalism_MainNotions_G_IsCs_three_le
import Theorems.hex_ca.hex_b6.Thm_GlobalTheory_Member_AALev_congruences_agree
import Theorems.hex_92.hex_6e.Thm_GlobalTheory_T_lattice_congruence_endomorphism
import Theorems.hex_f4.hex_5e.Thm_GlobalTheory_T_level_group_lift_exists
import Theorems.hex_26.hex_cd.Thm_GlobalTheory_T_level_lift_finite_congruence
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Lev GlobalTheory.IndefiniteRowSideFullHecke.LatticeBasisLifts GlobalTheory.GeoLevel
open GlobalTheory.Member (FinCong IotaOK)
open GlobalTheory.LevelCusp (IsMatch)
open GlobalTheory.Dict (castFr)
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GeoLevel
namespace GlobalTheory.GeoLevel
theorem _root_.solution : ∀ (D : D7) (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E) (l : Level H) (V : HSp D) (r : ℕ) (hr : V.rank = r) (β : GL (Fin r) (EAf D)) (Pg : Finset (Formalism.L2.DIV.Pl D.host.E)), IsLatBasis V hr β → (∀ w, w ∈ Pg ↔ l.Mb ≤ w.asIdeal) → l.Mb.IsRadical → ∀ (Dw : Datum H) (ι₀ : Dw.La →ₗ[𝓞 D.host.E] (Fin r → D.host.E)), LatEmb V (LinearMap.funLeft (𝓞 D.host.E) D.host.E (Fin.cast hr) ∘ₗ ι₀) → ∀ g : Formalism.L2.DIV.G0 Pg r, ∃ γ₀, Induces Dw l V hr ι₀ β Pg g γ₀ := by
  intro D H l V r hr β Pg hβ hPg hrad Dw ι₀ hι g
  obtain ⟨κ₀, h₀⟩ := GlobalTheory.T.level_group_lift_exists D H l V r hr β Pg hβ hPg g
  obtain ⟨c1, c2⟩ := GlobalTheory.T.level_lift_finite_congruence D H l V r hr β Pg hβ hPg
  have hk₀ := c1 g κ₀ h₀
  obtain ⟨γ₀, hγ⟩ := GlobalTheory.T.lattice_congruence_endomorphism D V Dw.La _ hι l.M (lt_of_lt_of_le (by norm_num) l.three_le) κ₀ hk₀
  refine ⟨γ₀, fun κ hκ a _ => ?_⟩
  obtain ⟨w', hw', e'⟩ := hγ a
  obtain ⟨w, hw, e⟩ := cong_latG_of_finCong (c2 hrad _ (isLift_inv_mul h₀ hκ))
    (hι.2 ▸ LinearMap.mem_range_self _ a :
      (LinearMap.funLeft (𝓞 D.host.E) D.host.E (Fin.cast hr) ∘ₗ ι₀) a ∈ latG V 1)
  refine ⟨(finHom V κ₀).1 *ᵥ w + w', add_mem ((GlobalTheory.Member.AALev.congruences_agree D V κ₀).1.2 hk₀ w hw) hw', ?_⟩
  change (finHom V κ).1 *ᵥ finVec V ((LinearMap.funLeft (𝓞 D.host.E) D.host.E (Fin.cast hr) ∘ₗ ι₀) a) -
    finVec V ((LinearMap.funLeft (𝓞 D.host.E) D.host.E (Fin.cast hr) ∘ₗ ι₀) (γ₀ a)) = _
  have e1 : (finHom V κ).1 = (finHom V κ₀).1 * (finHom V (κ₀⁻¹ * κ)).1 := by
    rw [← Units.val_mul, ← map_mul, mul_inv_cancel_left]
  have e3 : (finHom V κ₀).1 *ᵥ (l.M • w) = l.M • (finHom V κ₀).1 *ᵥ w := map_nsmul (finHom V κ₀).1.mulVecLin l.M w
  rw [nsmul_add, ← e', ← e3, ← e, Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← e1, sub_add_sub_cancel]
end GlobalTheory.GeoLevel
