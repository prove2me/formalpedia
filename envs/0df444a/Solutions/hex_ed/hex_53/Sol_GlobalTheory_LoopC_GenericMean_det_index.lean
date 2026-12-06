-- Prove2me | solution 1 for GlobalTheory.LoopC.GenericMean.det_index
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:22:38.758845+00:00
-- url     : https://prove2.me/submissions/053829a9-cc85-488a-ab17-97f6c9638fc8

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_7f.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBaseFlagComplementIntegralLattice
import Definitions.hex_9e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteLatticeDiscriminantModuleCardDetSq
import Definitions.hex_7d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardBiUnionLe
import Definitions.hex_fc.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IdxNOneMulAbsNorm
import Definitions.hex_c0.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneLeProdReal
import Definitions.hex_b4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardSublatticesBoundedDetLeSum
import Definitions.hex_44.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountTermsGramClassOverSublatticeStatement
import Definitions.hex_d4.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPowLeCardFlagQuotientStatement
import Definitions.hex_9f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExponentBookkeepingDivisorSumLeStatement
import Definitions.hex_e0.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClassNumberRootDiscFactorLeHHZStatement
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_2f.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CntClLeEncardMul
import Theorems.hex_a9.hex_65.Thm_GlobalTheory_LoopC_DetCard_idxN_dualInH
import Theorems.hex_d9.hex_a4.Thm_GlobalTheory_LoopC_DetCard_idxN_latIn
import Theorems.hex_04.hex_c6.Thm_GlobalTheory_LoopC_DetCard_isLattice_latIn_span
import Theorems.hex_33.hex_12.Thm_GlobalTheory_LoopC_Partner_det_sq
import Theorems.hex_dc.hex_61.Thm_GlobalTheory_Mass_DiscOrder_main
import Theorems.hex_b4.hex_01.Thm_GlobalTheory_Mass_RowPerp_swap_zero
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.GenericMean
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Mass GlobalTheory.LoopC.DetCard Formalism.HermitianLatticesTheory
theorem solution {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (h : V →ₗ⋆[K] V →ₗ[K] K)
    (hK : IsCMUnram K) (hs : h.IsSymm) (M P : Submodule (𝓞 K) V) (hM : M.FG) (hI : IsIntegralLat h M) (hP : P ≤ M)
    (hU : Submodule.span K (P : Set V) = Submodule.span K (M : Set V))
    (hn : ∀ x ∈ Submodule.span K (M : Set V), (∀ y ∈ Submodule.span K (M : Set V), h y x = 0) → x = 0) :
    idxN M P ≠ 0 ∧ latDetH h P = latDetH h M * idxN M P := by
  have hIP : IsIntegralLat h P := fun x hx y hy => hI x (hP hx) y (hP hy)
  obtain ⟨-, m3⟩ := Partner.det_sq h hK hs M hM hI hn
  obtain ⟨-, p3⟩ := Partner.det_sq h hK hs P (hM.of_le hP) hIP (hU ▸ hn)
  set U := Submodule.span K (M : Set V) with hUd
  have hsU : (hRes h U).IsSymm := ⟨fun x y => hs.eq x y⟩
  have hnU : (hRes h U).Nondegenerate :=
    ⟨fun x hx => Subtype.ext (hn x x.2 fun y hy => RowPerp.swap_zero hs (hx ⟨y, hy⟩)),
      fun x hx => Subtype.ext (hn x x.2 fun y hy => hx ⟨y, hy⟩)⟩
  have m1 : IsIntLat (hRes h U) (latIn U M) :=
    ⟨isLattice_latIn_span hM rfl, fun x hx y hy => hI x hx y hy⟩
  have p1 : IsIntLat (hRes h U) (latIn U P) :=
    ⟨isLattice_latIn_span (hM.of_le hP) hU, fun x hx y hy => hIP x hx y hy⟩
  obtain ⟨q1, q2⟩ := (DiscOrder.main K U _ hK hsU hnU _ p1).2.2.1 _ m1 (Submodule.comap_mono hP)
  rw [← idxN_latIn (U := U) (fun x hx => Submodule.subset_span hx)
    (fun x hx => Submodule.subset_span (hP hx))] at q1 q2
  refine ⟨q1, ?_⟩
  rw [p3, m3, idxN_dualInH h hU, idxN_dualInH h hUd.symm, q2, Nat.cast_mul, Nat.cast_pow,
    Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
