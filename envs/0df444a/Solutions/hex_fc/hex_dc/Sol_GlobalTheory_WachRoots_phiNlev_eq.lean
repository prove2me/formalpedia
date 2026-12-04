-- Prove2me | solution 1 for GlobalTheory.WachRoots.phiNlev_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:21:07.949639+00:00
-- url     : https://prove2.me/submissions/3eaf9d28-bd2a-4742-b900-221ee0e84f91

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_e1.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffExpSub
import Definitions.hex_32.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompletionLinesOfLatticeAtLevels
import Definitions.hex_c4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeExpansionAtLowLevelPoints
import Definitions.hex_da.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeAtLevelsIffUpToLevel
import Definitions.hex_66.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusMatrixFrameAtPrimitiveRootFactor
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_2b.hex_2e.Thm_GlobalTheory_LevelCompare_levN_smul
import Theorems.hex_d9.hex_18.Thm_GlobalTheory_LevelCompare_serMul_X_pow
import Theorems.hex_7b.hex_63.Thm_GlobalTheory_LevelCompare_serMul_mul
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WachRoots
open PowerSeries GlobalTheory.SenLines GlobalTheory.SenLines.Coords GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries GlobalTheory.WachPlace
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {f : ℕ}
    (W : LocWach PD LL O v f) (T : LocLat G Qp LL O) (i : ZMod f) (ζ : LL)
namespace GlobalTheory.WachRoots
theorem _root_.solution (φ : ↥(W.N T) → ↥(W.N T)) (hφ : ∀ y, (φ y : W.DD T) = W.φD T y) {w : LL⟦X⟧} (hw : IsUnit w)
    (hQ : W.lev i ζ W.Q = X * w) :
    phiNlev W T i ζ = serSpan LL (Set.range fun y => W.levN T i ζ (φ y)) := by
  unfold phiNlev
  congr 1
  ext u
  constructor
  · rintro ⟨y, hy, hu, m, hm, h⟩
    refine ⟨⟨y, hy⟩, ?_⟩
    have hl : IsLaurent (W.levN T i ζ (φ ⟨y, hy⟩)) := W.levN_supp T i ζ _
    rw [show (⟨_, hm⟩ : ↥(W.N T)) = W.Q ^ m • φ ⟨y, hy⟩ from Subtype.ext (by rw [Submodule.coe_smul, hφ]),
      LevelCompare.levN_smul, map_pow, hQ] at h
    obtain ⟨w', hw'⟩ := hw.exists_right_inv
    have h2 := congrArg (serMul (w' ^ m)) h
    rw [← LevelCompare.serMul_mul _ _ hu, ← LevelCompare.serMul_mul _ _ hl, ← mul_pow, mul_left_comm, mul_comm w',
      hw', mul_one] at h2
    funext j
    have := congrFun h2 (j + m)
    rw [LevelCompare.serMul_X_pow, LevelCompare.serMul_X_pow, add_sub_cancel_right] at this
    exact this.symm
  · rintro ⟨y, rfl⟩
    refine ⟨y, y.2, W.levN_supp T i ζ _, 0, by rw [pow_zero, one_smul, ← hφ]; exact (φ y).2, ?_⟩
    rw [← LevelCompare.levN_smul]
    congr 1
    exact Subtype.ext (congrArg (W.Q ^ 0 • ·) (hφ y))
end GlobalTheory.WachRoots
