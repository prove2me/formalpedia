-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.DualityBasisChange.linIndep_of_gram_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:06:08.169081+00:00
-- url     : https://prove2.me/submissions/6cd61c93-6cdf-483c-8257-2155be0ff4a8

import Mathlib
import Definitions.hex_d5.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_LocGlobInt
import Definitions.hex_21.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SecondFlagXsLeBigBlock
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_5f.hex_01.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CntNotInt
import Definitions.hex_c2.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_EqZeroOfMulVec
import Definitions.hex_66.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DensFrame
import Theorems.hex_3d.hex_70.Thm_Formalism_BasicNotions_SkeletonIndexLemmas_h_smul_left
import Theorems.hex_25.hex_f1.Thm_Formalism_HermitianLattices_Ext_L3_BallB_IsStep_change
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical ValuativeRel
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.DualityBasisChange
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
  {δ : ∀ p : PlF D, (D.s.atP p).Fp}
namespace Formalism.L2.SG.Pf.Cnt.DualityBasisChange
theorem _root_.solution {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
    {M : Loc.Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : Loc.HermSp M V)
    {ι : Type} [Fintype ι] [DecidableEq ι] (g : ι → V)
    (hdet : IsUnit (Matrix.of fun a b => H.h (g b) (g a)).det) : LinearIndependent M.L.O g := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hzero : ∀ y, H.h 0 y = 0 := fun y => by
    have e := H.h_add_left 0 0 y
    rw [add_zero] at e
    linear_combination -e
  have e : ∀ a, ∑ b, (c b : E) * H.h (g b) (g a) = 0 := by
    intro a
    let φ : V →+ E := ⟨⟨fun x => H.h x (g a), hzero _⟩, fun x y => H.h_add_left x y _⟩
    calc ∑ b, (c b : E) * H.h (g b) (g a) = ∑ b, H.h (c b • g b) (g a) :=
          Finset.sum_congr rfl fun b _ => (H.h_smul_left (c b : E) (g b) (g a)).symm
      _ = φ (∑ b, c b • g b) := (map_sum φ _ _).symm
      _ = 0 := by rw [hc]; exact hzero _
  have hmv : Matrix.mulVec (Matrix.of fun a b => H.h (g b) (g a)) (fun b => (c b : E)) = 0 := by
    funext a
    change ∑ b, H.h (g b) (g a) * (c b : E) = 0
    rw [← e a]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  have h0 : (fun b => (c b : E)) = 0 := by
    have h1 := congrArg (Matrix.mulVec (Matrix.of fun a b => H.h (g b) (g a))⁻¹) hmv
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
  exact Subtype.ext (congrFun h0 i)
end Formalism.L2.SG.Pf.Cnt.DualityBasisChange
