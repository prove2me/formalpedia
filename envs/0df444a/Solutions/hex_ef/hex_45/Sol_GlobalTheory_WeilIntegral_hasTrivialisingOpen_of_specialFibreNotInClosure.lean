-- Prove2me | solution 1 for GlobalTheory.WeilIntegral.hasTrivialisingOpen_of_specialFibreNotInClosure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:57:26.310149+00:00
-- url     : https://prove2.me/submissions/99e40516-2aee-4a24-9205-6a944ef6593f

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_60.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RigidifiedOfChart
import Definitions.hex_52.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivialisingOpenExists
import Theorems.hex_69.hex_03.Thm_GlobalTheory_WeilIntegral_exists_open_generic_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_90.hex_bc.Thm_GlobalTheory_ChartRig_exists_gen_pull
import Theorems.hex_6d.hex_d5.Thm_GlobalTheory_IsQuasiRegularSeq_of_isLocalization
import Theorems.hex_30.hex_c6.Thm_GlobalTheory_PDivGroup_TorsionTower_LieCorr_semi
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_f4.hex_13.Thm_GlobalTheory_TorsionFixedAut_exists_gen_pull
import Theorems.hex_a1.hex_95.Thm_GlobalTheory_geometricallyIntegral_of_smooth
import Theorems.hex_26.hex_82.Thm_GlobalTheory_isIntegral_of_smooth_of_geometricallyConnected
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.HTLat
open GlobalTheory GlobalTheory.WeilIntegral
namespace GlobalTheory.WeilIntegral
theorem _root_.solution (p : ℕ) [Fact p.Prime] (C : Type) [Field C]
    (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [hp : Fact ¬IsUnit (p : O)]
    (Λ : Type) [CommRing Λ] [StarRing Λ] (P : Point p v O Λ) (h : SpecialFibreNotInClosure p O) :
    HasTrivialisingOpen P := by
  have hinj := P.integers.hom_inj
  have : IsDomain O := hinj.isDomain (algebraMap O C)
  have : IsFractionRing O C := P.integers.isFractionRing
  have := P.semi.smooth
  have := P.semi.geomConnected
  have : IsIntegral P.G.left := isIntegral_of_smooth_of_geometricallyConnected P.G.hom
  have := geometricallyIntegral_of_smooth P.G.hom
  have : IsPreimmersion (spMap (algebraMap O C)) := IsPreimmersion.of_isLocalization (nonZeroDivisors O)
  have : IsPreimmersion P.gen := MorphismProperty.of_isPullback P.gen_pull.1.flip ‹_›
  obtain ⟨m, hm, hpm⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.2 hp.out)
  obtain ⟨x, hx⟩ := P.G.hom.surjective (⟨m, hm.isPrime⟩ : PrimeSpectrum O)
  have := P.A.isAb.smooth
  have := P.A.isAb.geomConnected
  have : IsIntegral P.A.A.left := isIntegral_of_smooth_of_geometricallyConnected P.A.A.hom
  obtain ⟨a⟩ : Nonempty P.A.A.left := inferInstance
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 (P.A.isLB.cover.ge (Set.mem_univ a))
  obtain ⟨W, hW, hWV⟩ := P.gen.isEmbedding.isInducing.isOpen_iff.1 (P.A.L.U i).isOpen
  obtain ⟨U, hU, hUW⟩ := exists_open_generic_le p O h P.G.hom x (by rw [hx]; exact hpm) ⟨W, hW⟩
    ⟨P.gen a, hWV.ge hi⟩
  refine ⟨U, hU, ChartRig.exists_gen_pull _ _ i P.A.isLB fun y _ => hWV.le (hUW _ y.2 ?_)⟩
  rw [← Scheme.Hom.comp_apply, P.gen_pull.1.w, Scheme.Hom.comp_apply]
  have e : ∀ z : PrimeSpectrum C, Ideal.comap (algebraMap O C) z.asIdeal = ⊥ := fun z => by
    rw [Ideal.eq_bot_of_prime z.asIdeal]
    exact Ideal.comap_bot_of_injective _ hinj
  exact e _
end GlobalTheory.WeilIntegral
