-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_exists_smul_mem_span_of_mem_span_5603832cb1fc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:16:38.844858+00:00
-- url     : https://prove2.me/submissions/f7330b05-e579-446a-9c64-90c6b59ff09c

import Mathlib
import Definitions.hex_d6.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenNear
import Definitions.hex_27.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartNakayamaGenAgree
import Definitions.hex_1e.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartNakayamaGenLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChartNakayamaGen
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ChartNakayamaGen
theorem _root_.solution {T : Submonoid (MRingOver S ι)} {M : Type} [AddCommGroup M]
    [Module (MRingOver S ι) M] {Z : Set (LocalizedModule T M)} {w : LocalizedModule T M}
    (hw : w ∈ Submodule.span (Localization T) Z) :
    ∃ v ∈ T, v • w ∈ Submodule.span (MRingOver S ι) Z := by
  induction hw using Submodule.span_induction with
  | mem x hx => exact ⟨1, T.one_mem, by rw [one_smul]; exact Submodule.subset_span hx⟩
  | zero => exact ⟨1, T.one_mem, by rw [smul_zero]; exact zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨v, hv, hvx⟩ := hx
    obtain ⟨v', hv', hvy⟩ := hy
    refine ⟨v * v', T.mul_mem hv hv', ?_⟩
    rw [smul_add]
    refine add_mem ?_ ?_
    · rw [mul_comm, mul_smul]
      exact Submodule.smul_mem _ _ hvx
    · rw [mul_smul]
      exact Submodule.smul_mem _ _ hvy
  | smul l x _ hx =>
    obtain ⟨v, hv, hvx⟩ := hx
    obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective T l
    refine ⟨s * v, T.mul_mem s.2 hv, ?_⟩
    have key : ((s : MRingOver S ι) * v) • (IsLocalization.mk' (Localization T) b s • x) = b • (v • x) := by
      rw [← algebraMap_smul (Localization T) ((s : MRingOver S ι) * v), ← algebraMap_smul (Localization T) b,
        ← algebraMap_smul (Localization T) v, smul_smul, smul_smul, map_mul, mul_right_comm,
        IsLocalization.mk'_spec']
    rw [key]
    exact Submodule.smul_mem _ b hvx
end GroundTheory.Heights₂.Heights.HilbertSamuel.ChartNakayamaGen
