-- Prove2me | solution 1 for GlobalTheory.MaxCusp.exists_isLZBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:05:49.126643+00:00
-- url     : https://prove2.me/submissions/eb686fdc-695b-4f70-8296-d872598eba3a

import Mathlib
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain
import Definitions.hex_b2.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsHermOfMemLZ
import Definitions.hex_04.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsLZBasis
import Theorems.hex_51.hex_df.Thm_GlobalTheory_MaxCusp_finrank_hermSub
import Theorems.hex_68.hex_8b.Thm_GlobalTheory_MaxCusp_mem_latZ
import Theorems.hex_fd.hex_16.Thm_GlobalTheory_MaxCusp_discrete_latZ
import Theorems.hex_6a.hex_05.Thm_GlobalTheory_MaxCusp_span_latZ
import Theorems.hex_57.hex_f6.Thm_GlobalTheory_MaxCusp_isHerm_of_mem_LZ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MaxCusp
open NumberField Complex MeasureTheory Module ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r d : ℕ} (X : Data E r)
namespace GlobalTheory.MaxCusp
theorem _root_.solution {g : ℕ} (hg : 0 < g) : ∃ ω, IsLZBasis (d := d) X g ω := by
  have := discrete_latZ (d := d) X hg
  have : IsZLattice ℝ (latZ X d g) := ⟨span_latZ X hg⟩
  have hrank : Module.finrank ℤ (latZ X d g) = d * d * Fintype.card X.Ψ := by
    rw [ZLattice.rank ℝ (latZ X d g), finrank_hermSub]
  set bZ := Module.finBasisOfFinrankEq ℤ (latZ X d g) hrank
  set eR := bZ.ofZLatticeBasis ℝ (latZ X d g)
  have heR : ∀ j, eR j = (bZ j : hermSub X.Ψ d) := fun j => bZ.ofZLatticeBasis_apply ℝ _ j
  have hli : LinearIndependent ℝ (fun j => (eR j).1) :=
    eR.linearIndependent.map' (hermSub X.Ψ d).subtype (Submodule.ker_subtype _)
  have hc : ∀ (m : ℤ) (v : X.Ψ → Fin d → Fin d → ℂ), (m : ℂ) • v = (m : ℝ) • v := fun m v => by
    rw [← Complex.ofReal_intCast, Complex.coe_smul]
  refine ⟨fun j => (eR j).1, fun j => ?_, fun b hb => ?_, hli⟩
  · rw [← mem_latZ, heR]; exact (bZ j).2
  · set b' : latZ X d g := ⟨⟨b, isHerm_of_mem_LZ X hb⟩, hb⟩
    set n := bZ.repr b'
    have h1 := congrArg (fun v : latZ X d g => v.1.1) (bZ.sum_repr b')
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at h1
    have hb' : b = ∑ j, (n j : ℂ) • (eR j).1 := by
      refine h1.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
      rw [heR, Int.cast_smul_eq_zsmul]
    refine ⟨n, hb', fun n' hn' => ?_⟩
    have e : ∑ j, (n' j : ℝ) • (eR j).1 = ∑ j, (n j : ℝ) • (eR j).1 := by
      have := hn'.symm.trans hb'
      simpa only [hc] using this
    have hz := Fintype.linearIndependent_iff.1 hli (fun j => (n' j : ℝ) - n j) (by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [e, sub_self])
    funext j
    have := sub_eq_zero.1 (hz j)
    exact_mod_cast this
end GlobalTheory.MaxCusp
