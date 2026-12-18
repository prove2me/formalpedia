-- Prove2me | solution 1 for GlobalTheory.LevMuDet.normOne_idele_eq_hilbert90_part_at_primes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-17T23:55:08.538616+00:00
-- url     : https://prove2.me/submissions/1e18c49f-9a4a-41e4-ae05-bd636ef87695

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_94.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_XiEntryInvariant
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_df.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPowEqSpan
import Definitions.hex_b4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DetIntOfLevel
import Definitions.hex_f9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MuCharacterDetLevelEqLocalTameProduct
import Theorems.hex_a6.hex_57.Thm_GlobalTheory_LevMuDet_prV_eq_one
import Theorems.hex_63.hex_20.Thm_GlobalTheory_LevMuDet_evP_div_h90_eq_one
import Theorems.hex_0c.hex_cf.Thm_GlobalTheory_LevMuDet_component_mulIndicator_of_mem
import Theorems.hex_d1.hex_a9.Thm_GlobalTheory_LevMuDet_component_mulIndicator_of_notMem
import Theorems.hex_8d.hex_58.Thm_GlobalTheory_LevMuDet_eq_map_or_eq_map_conj_of_liesOver
import Theorems.hex_82.hex_23.Thm_GlobalTheory_LevMuDet_component_transport_eq_zero
import Theorems.hex_62.hex_89.Thm_GlobalTheory_LevMuDet_component_transport_conj_eq_zero
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_29.hex_7e.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_a2
import Theorems.hex_b9.hex_6b.Thm_GlobalTheory_MuConj_conjP_involutive
import Theorems.hex_1a.hex_84.Thm_PI_OddDualWeyl_Intw_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LevMuDet
open GlobalTheory.Mem.Col2 GlobalTheory.Mem.ReadEx GlobalTheory.Mem.LocTriv Formalism.L2.Host
open Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Fields} (s : Seam D X)
variable {s} (ι : AfE X.F X.E ≃+* AfE D.host.F D.host.E) (hrat : ∀ x : X.E, ι (x ⊗ₜ[X.F] 1) = s.iE x ⊗ₜ[D.host.F] 1)
  (hint : ∀ y, ι y ∈ RInt D.host.F D.host.E ↔ y ∈ RInt X.F X.E)
include hrat hint
set_option maxHeartbeats 800000
namespace GlobalTheory.LevMuDet
theorem _root_.solution (hs : s.Ok) {S : Finset (HeightOneSpectrum (𝓞 X.E))} (hS : ∀ P ∈ S, conjPrime₂ P ∉ S) {y : (AfE X.F X.E)ˣ}
    (hy : Units.map ι.toRingHom.toMonoidHom y ∈ U1 (sigD D)) {P : HeightOneSpectrum (𝓞 X.E)} (hP : P ∈ S)
    {v : HeightOneSpectrum (𝓞 D.host.F)} (hv : IsOver v (seamP s P)) :
    Formalism.UG.prV (E := D.host.E) v ((Units.map ι.toRingHom.toMonoidHom y /
      h90 (sigD D) (Units.map ι.toRingHom.toMonoidHom (partAf X.F y S)) : (AfE D.host.F D.host.E)ˣ) : AfE D.host.F D.host.E) = 1 := by
  refine prV_eq_one fun Q hQ => ?_
  set σ := Formalism.UG.sigR (sigD D) (FiniteAdeleRing (𝓞 D.host.F) D.host.F) with hσ
  set x := partAf X.F y S with hx
  have hn : ι y * σ (ι y) = 1 := congrArg Units.val (show _ * _ = 1 from hy)
  have key : evP D.host.F Q (ι y) * evP D.host.F Q (σ (ι x)) = evP D.host.F Q (ι x) := by
    rcases eq_map_or_eq_map_conj_of_liesOver s hs hv hQ with rfl | rfl
    · have a1 := component_transport_eq_zero ι hrat hint (P := P) (z := x - y) (by rw [map_sub, component_mulIndicator_of_mem y hP, sub_self])
      have a2 := component_transport_conj_eq_zero ι hrat hint hs (P := P) (z := x - 1) (by rw [map_sub, component_mulIndicator_of_notMem y (hS P hP), map_one, sub_self])
      rw [map_sub, map_sub, sub_eq_zero] at a1
      rw [map_sub, map_sub, map_sub, map_one, map_one, map_one, sub_eq_zero] at a2
      rw [a1, a2, mul_one]
    · have a1 := component_transport_eq_zero ι hrat hint (P := conjPrime₂ P) (z := x - 1) (by rw [map_sub, component_mulIndicator_of_notMem y (hS P hP), map_one, sub_self])
      have a2 := component_transport_conj_eq_zero ι hrat hint hs (P := conjPrime₂ P) (z := x - y)
        (by rw [GlobalTheory.MuConj.conjP_involutive, map_sub, component_mulIndicator_of_mem y hP, sub_self])
      rw [map_sub, map_sub, map_one, map_one, sub_eq_zero] at a1
      rw [map_sub, map_sub, map_sub, sub_eq_zero] at a2
      rw [a1, a2, ← map_mul, hn, map_one]
  exact evP_div_h90_eq_one _ _ _ Q key
end GlobalTheory.LevMuDet
