-- Prove2me | solution 1 for UpperTheory.V.Ws.Pt.adicPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T13:31:38.757164+00:00
-- url     : https://prove2.me/submissions/d5d299d0-7a15-4437-af66-8329913e5a86

import Definitions.hex_08.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ResidueFlagPoints_ResLeMemDec
import Definitions.hex_e7.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_CopNormLt
import Definitions.hex_0f.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_DvrFacts
import Definitions.hex_dc.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ResidueFlagPoints_ResLeCont
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_f3.hex_f9.Thm_Formalism_FourierDecayAlt_P_Ux11_Norming_eq
import Theorems.hex_9d.hex_cf.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_eq
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_ad.hex_3a.Thm_Formalism_MainNotions_LevelRaisingOperators_Rep_eq
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_a5.hex_46.Thm_GlobalTheory_Ex_AbPartIso_Carries_eq
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_fd.hex_8f.Thm_GlobalTheory_RayZeta_IsRayValue_eq
import Theorems.hex_6e.hex_d5.Thm_GlobalTheory_SeriesTie_HeckeTie_eq
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_09.hex_c9.Thm_GlobalTheory_ZH_ClosedImm_Alone_eq
import Theorems.hex_e3.hex_4d.Thm_GlobalTheory_ZH_FibTorus_OnlyShort_eq
import Theorems.hex_c0.hex_14.Thm_PI_TCS_Tr_eq
import Theorems.hex_3e.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_TCPf_IsTayF_eq
import Theorems.hex_15.hex_7a.Thm_UpperTheory_V_GradeZeroInterpolatingElement_coPt
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws GlobalTheory.CuspRep GlobalTheory.GalOfCusp
open UpperTheory UpperTheory.V UpperTheory.V.Ws UpperTheory.V.Ws.Pt
namespace UpperTheory.V.Ws.Pt
theorem _root_.solution {l : ℕ} [Fact l.Prime] (c : Coef l) {R : Type} [CommRing R] [Algebra c.O R] [IsCO c.O R]
    (y : R →ₐ[c.O] PadicAlgCl l) {Γ : Type} [TopologicalSpace Γ] (f : Γ → R) (hf : AdicCont (maximalIdeal R) f) :
    Continuous fun g => y (f g) := by
  obtain ⟨a, ha1, ha0, hbd⟩ := ((coPt c R).1 y).2
  rw [continuous_iff_continuousAt]
  intro g0
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε ha1
  have hopen := (hf N).isOpen_fiber (Ideal.Quotient.mk (maximalIdeal R ^ N) (f g0))
  filter_upwards [hopen.mem_nhds rfl] with g hg
  have hmem : f g - f g0 ∈ maximalIdeal R ^ N := Ideal.Quotient.eq.mp hg
  rw [dist_eq_norm, ← map_sub]
  exact lt_of_le_of_lt (hbd N _ hmem) hN
end UpperTheory.V.Ws.Pt
