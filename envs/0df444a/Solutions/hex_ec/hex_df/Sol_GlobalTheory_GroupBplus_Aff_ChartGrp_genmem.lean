-- Prove2me | solution 1 for GlobalTheory.GroupBplus.Aff.ChartGrp.genmem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T22:55:41.911971+00:00
-- url     : https://prove2.me/submissions/55938282-c4cc-4e9b-b369-9b2ac45368d0

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_d5.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMapComp
import Definitions.hex_e8.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgHomCompEq
import Definitions.hex_6b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionChartRangeInjectiveEmbeddingStatement
import Definitions.hex_75.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInjectiveEmbeddingMinimalPrimeStatement
import Definitions.hex_17.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatAlgebraicTensorChartRingStatement
import Definitions.hex_b5.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPrechartGroup
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_f4.hex_cf.Thm_GlobalTheory_IsPolynomialFunction_continuous
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_de.hex_69.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_SmoothFn_continuous
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff GlobalTheory.GroupBplus.Aff.ChartGrp
namespace GlobalTheory.GroupBplus.Aff.ChartGrp
theorem _root_.solution : ∀ (R : Type) [CommRing R] (G : Over (Sp R)) (W : G.left.Opens) (B L : Type) [CommRing B] [IsDomain B] [Field L] [Algebra R B] [Algebra R L] (em : B →ₐ[R] L), Function.Injective em → ∀ z : SpAlg R B ⟶ G, (Set.range z.left ∩ (W : Set G.left)).Nonempty → Set.range (spOver em ≫ z).left ⊆ W := by
  intro R _ G W B L _ _ _ _ _ em hem z hne
  obtain ⟨_, ⟨x, rfl⟩, hy⟩ := hne
  rintro _ ⟨t, rfl⟩
  let t' : PrimeSpectrum L := t
  let x' : PrimeSpectrum B := x
  have hbot : (PrimeSpectrum.comap (em : B →+* L) t').asIdeal = ⊥ := by
    show Ideal.comap _ t'.asIdeal = ⊥
    rw [show t'.asIdeal = ⊥ from Ideal.eq_bot_of_prime _]
    exact Ideal.comap_bot_of_injective _ hem
  have hsp : PrimeSpectrum.comap (em : B →+* L) t' ⤳ x' :=
    (PrimeSpectrum.le_iff_specializes _ _).1 (by
      show (PrimeSpectrum.comap (em : B →+* L) t').asIdeal ≤ x'.asIdeal
      rw [hbot]; exact bot_le)
  exact (hsp.map z.left.continuous).mem_open W.isOpen hy
end GlobalTheory.GroupBplus.Aff.ChartGrp
