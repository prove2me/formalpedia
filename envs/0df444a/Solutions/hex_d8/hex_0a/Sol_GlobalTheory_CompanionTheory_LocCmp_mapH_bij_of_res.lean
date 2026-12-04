-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocCmp.mapH_bij_of_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:35:16.237102+00:00
-- url     : https://prove2.me/submissions/649e0357-9ce4-4afe-9f4c-d3cbe1fa794e

import Mathlib
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_ed.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMapStatement
import Definitions.hex_c3.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHBijOfRes
import Theorems.hex_42.hex_0d.Thm_GlobalTheory_CompanionTheory_LocCmp_H_succ_zero
import Theorems.hex_7c.hex_9f.Thm_CrystallineSemistableComparison_P_cls_surj
import Theorems.hex_dd.hex_9c.Thm_CrystallineSemistableComparison_P_mapH_cls
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CrystallineSemistableComparison.Pb.Cut.frame_shift_domain



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocCmp
variable {R : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.LocCmp
theorem _root_.solution {K L : Cx.{1} R} (φ : Cx.Hom K L (RingHom.id R)) {M M' : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] (ε : M →ₗ[R] K.X 0) (ε' : M' →ₗ[R] L.X 0) (a : M →ₗ[R] M')
    (ha : Function.Bijective a) (hc : ∀ x, φ.f 0 (ε x) = ε' (a x)) (hK : K.ResUpTo 1 ε) (hL : L.ResUpTo 1 ε') (n : ℕ) :
    Function.Bijective (φ.mapH n) := by
  cases n with
  | zero =>
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨u, hu, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj K 0).1 x
      rw [CrystallineSemistableComparison.P.mapH_cls φ 0 u hu (by rw [φ.comm, hu, map_zero]), (CrystallineSemistableComparison.P.cls_surj L 0).2.1] at hx
      have h0 : φ.f 0 u = 0 := hx
      obtain ⟨y, hy⟩ := hK.2.2.1 u hu
      rw [one_smul] at hy
      subst hy
      rw [hc] at h0
      have h1 : a y = 0 := by simpa using hL.2.1 (a y) h0
      have h2 : y = 0 := ha.1 (h1.trans (map_zero a).symm)
      rw [(CrystallineSemistableComparison.P.cls_surj K 0).2.1]
      change ε y = 0
      rw [h2, map_zero]
    · intro z
      obtain ⟨v, hv, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj L 0).1 z
      obtain ⟨t, ht⟩ := hL.2.2.1 v hv
      rw [one_smul] at ht
      obtain ⟨s, rfl⟩ := ha.2 t
      subst ht
      refine ⟨K.cls (ε s) (hK.1 s), ?_⟩
      rw [CrystallineSemistableComparison.P.mapH_cls φ 0 _ _ (by rw [hc]; exact hv)]
      exact (CrystallineSemistableComparison.P.cls_surj L 0).2.2.1 _ _ _ _ |>.2 (by rw [hc, sub_self]; exact Submodule.zero_mem _)
  | succ n =>
    constructor
    · intro x y _
      rw [H_succ_zero hK n x, H_succ_zero hK n y]
    · intro y
      exact ⟨0, by rw [H_succ_zero hL n y, map_zero]⟩
end GlobalTheory.CompanionTheory.LocCmp
