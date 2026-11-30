-- Prove2me | solution 1 for GlobalTheory.MinorShiftJet.support_subst_rename
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T20:34:26.468934+00:00
-- url     : https://prove2.me/submissions/66367eb2-84ad-479d-a404-52396b105d56

import Mathlib
import Definitions.hex_b8.hex_e5.Def_Formalism_LocalToGlobal_CharacterGerms_ContentLargeFromSupplies
import Definitions.hex_9e.hex_92.Def_Formalism_LocalToGlobal_CharacterGerms_ContentZeroAt
import Definitions.hex_46.hex_01.Def_Formalism_LocalToGlobal_CharacterGerms_LatticeInclusionFormsInjective
import Definitions.hex_4f.hex_de.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffIterateZero
import Definitions.hex_7e.hex_fb.Def_Formalism_LocalToGlobal_CharacterGerms_CartesianBoundOnCurves
import Definitions.hex_ef.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ConstantCoeffSubstSame
import Definitions.hex_6c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_BlockOfNormalForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open MvPowerSeries Formalism.IncomingBounds Formalism.UnitaryBoundIntegral Formalism.L2.FormalSeriesBounds
open GlobalTheory GlobalTheory.MinorShiftJet
variable {K : Type} [Field K]
namespace GlobalTheory.MinorShiftJet
theorem _root_.solution {σ ι τ : Type} [Finite σ] [Finite ι] (f : ι → τ) (a : σ → MvPowerSeries ι K)
    (ha : ∀ s, constantCoeff (a s) = 0) (b : σ → MvPowerSeries τ K) (hb : ∀ s, b s = rename f (a s))
    (F : MvPowerSeries σ K) (m : τ →₀ ℕ) (h : coeff m (subst b F) ≠ 0) : ∀ x ∈ m.support, ∃ c, x = f c := by
  have : subst b F = rename f (subst a F) := by
    rw [rename_eq_subst, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero ha) (HasSubst.X_comp f)]
    congr 1
    funext s
    rw [hb, rename_eq_subst]
  rw [this] at h
  have hm : m ∈ Set.range (Finsupp.mapDomain f) := by
    by_contra hc
    exact h (coeff_rename_eq_zero f _ hc)
  obtain ⟨u, rfl⟩ := hm
  intro x hx
  obtain ⟨c, _, hc⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hx)
  exact ⟨c, hc.symm⟩
end GlobalTheory.MinorShiftJet
