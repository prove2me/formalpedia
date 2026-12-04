-- Prove2me | solution 1 for GlobalTheory.GeoActCompare.TameConj.isInvTame_of_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T16:20:17.393519+00:00
-- url     : https://prove2.me/submissions/50f2b655-c1f7-4051-b392-b4014a364392

import Mathlib
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
import Definitions.hex_10.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteUnitChineseRemainder
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_fb.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameCharacterFromProduct
import Theorems.hex_35.hex_45.Thm_GlobalTheory_GeoActCompare_TameConj_tmul_mem_intAE
import Theorems.hex_ed.hex_fc.Thm_GlobalTheory_GeoActCompare_TameConj_mul_mem_idealHat
import Theorems.hex_25.hex_c6.Thm_GlobalTheory_GeoActCompare_TameConj_cA_mem_idealHat
import Theorems.hex_51.hex_b9.Thm_GlobalTheory_GeoActCompare_TameConj_bar_bar
import Theorems.hex_4d.hex_1f.Thm_GlobalTheory_GeoActCompare_TameConj_cA_cA
import Theorems.hex_1a.hex_e6.Thm_GlobalTheory_GeoActCompare_TameConj_conj_quot_congr
import Theorems.hex_4e.hex_87.Thm_GlobalTheory_GeoActCompare_TameConj_finUnit_of_unit
import Theorems.hex_02.hex_c7.Thm_GlobalTheory_GeoActCompare_TameConj_FinUnit_mul
import Theorems.hex_06.hex_10.Thm_GlobalTheory_GeoActCompare_TameConj_FinUnit_inv
import Theorems.hex_08.hex_c6.Thm_GlobalTheory_GeoActCompare_TameConj_FinUnit_conj
import Theorems.hex_5f.hex_6e.Thm_GlobalTheory_GeoActCompare_TameConj_exists_congr
import Theorems.hex_d5.hex_3b.Thm_GlobalTheory_GeoActCompare_TameConj_chiProd_resI
import Theorems.hex_28.hex_50.Thm_GlobalTheory_GeoActCompare_TameConj_circle_step
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d0.hex_0b.Thm_Formalism_L2_Pj_PiHalf_coprime
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_83.hex_3e.Thm_Formalism_MainNotions_G_IsCs_three_le
import Theorems.hex_8d.hex_12.Thm_GlobalTheory_IdemSupport_finPart_cA_mem
import Theorems.hex_c8.hex_83.Thm_GlobalTheory_IdemSupport_mem_intAE_iff
import Theorems.hex_9f.hex_02.Thm_GlobalTheory_IdemSupport_parts_cA
import Theorems.hex_56.hex_71.Thm_GlobalTheory_UnitResidue_exists_finUnit_congMod
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GeoActCompare GlobalTheory.GeoActCompare.TameConj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Lev GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.GeoActCompare
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.LevelLiftConditions (idealHat CongMod)
open GlobalTheory.IdemSupport (mem_intAE_iff parts_cA finPart_cA_mem)
variable {D : D7}
set_option maxHeartbeats 800000
namespace GlobalTheory.GeoActCompare.TameConj
theorem _root_.solution : ∀ (D : D7) (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E) (l : Level H) (Pg : Finset (Formalism.L2.DIV.Pl D.host.E)) (hle : ∀ w : ↥Pg, l.Mb ≤ w.1.asIdeal) (K : Type) [Field K] (σ : K →+* ℂ) (μ : (AE D)ˣ →* Circle) (χ : ∀ w : ↥Pg, (Formalism.L2.DIV.kP w.1)ˣ →* Kˣ), (∀ x : (AE D)ˣ, cA D (x : AE D) = (x : AE D) → μ x = 1) → LevelLiftConditions.IsInvTame σ l.Mb (l.Mb.map (H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E)) μ (chiProd hle χ) → LatticeBasisLifts.IsInvTame σ Pg μ χ := by
  intro D H l Pg hle K _ σ μ χ hfix hT x u ub hx hu hub
  have hM : l.Mb * l.Mb.map (H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E) ≠ ⊥ := by
    rw [l.prod, Ne, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]
    have := l.three_le
    omega
  have hI : l.Mb ≠ ⊥ := fun h => hM (by rw [h, Ideal.bot_mul])
  have hJ : l.Mb.map (H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E) ≠ ⊥ := fun h => hM (by rw [h, Ideal.mul_bot])
  have hIJ : ∀ b ∈ l.Mb, H.bar b ∈ l.Mb.map (H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E) :=
    fun b hb => Ideal.mem_map_of_mem _ hb
  have hJI : ∀ b ∈ l.Mb.map (H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E), H.bar b ∈ l.Mb := fun b hb => by
    obtain ⟨c, hc, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ H.bar.surjective).1 hb
    exact (bar_bar H c).symm ▸ hc
  obtain ⟨a, ha, ha2⟩ := exists_congr hI u.1 hu
  obtain ⟨b, hb, hb2⟩ := exists_congr hI ub.1 hub
  obtain ⟨X, hX, hX1, hX2⟩ := GlobalTheory.UnitResidue.exists_finUnit_congMod D _ _ hI hJ l.coprime a
    (ha ▸ (Units.map (resI D.host.F l.Mb hI).toMonoidHom u).isUnit)
  have hxu := finUnit_of_unit hx hu
  obtain ⟨hY1, hY2⟩ := conj_quot_congr (finPart D) (cA D) (intAE D) (idealHat D l.Mb) (idealHat D _)
    (fun z hz y hy => mul_mem_idealHat hz hy) (fun z hz => finPart_cA_mem hz)
    (fun z hz => cA_mem_idealHat H hIJ hz) (fun z hz => cA_mem_idealHat H hJI hz) x X (X⁻¹ : (AE D)ˣ) X.mul_inv _ _
    (tmul_mem_intAE b) ha2 hX1 hX2 hX.2.2 hb2
  have h1 := hT X hX a (Units.map (resI D.host.F l.Mb hI).toMonoidHom u) ha hX1 hX2
  have h2 := hT (Units.map (cA D).toMonoidHom (x * X⁻¹)) (FinUnit_conj (FinUnit_mul hxu (FinUnit_inv hX))) b
    (Units.map (resI D.host.F l.Mb hI).toMonoidHom ub) hb hY1 hY2
  have h3 := hfix (x * X⁻¹ * Units.map (cA D).toMonoidHom (x * X⁻¹)) (by
    show cA D (((x * X⁻¹ : (AE D)ˣ) : AE D) * cA D ((x * X⁻¹ : (AE D)ˣ) : AE D)) =
      ((x * X⁻¹ : (AE D)ˣ) : AE D) * cA D ((x * X⁻¹ : (AE D)ˣ) : AE D)
    rw [RingHom.map_mul, cA_cA, mul_comm])
  exact (circle_step μ x X _ _ _ h1 h2 h3).trans (chiProd_resI hI hle σ χ u ub).symm
end GlobalTheory.GeoActCompare.TameConj
