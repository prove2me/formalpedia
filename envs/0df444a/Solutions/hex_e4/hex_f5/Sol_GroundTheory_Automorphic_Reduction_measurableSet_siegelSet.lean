-- Prove2me | solution 1 for GroundTheory.Automorphic.Reduction.measurableSet_siegelSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:49:17.974647+00:00
-- url     : https://prove2.me/submissions/8ded8758-5fa1-4180-81e6-a0ec11cb006c

import Mathlib
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_39.hex_12.Def_GroundTheory_AutomorphicForms_ReductionSplitting
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_0d.hex_82.Def_GroundTheory_AutomorphicForms_ReductionLocalVolume
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
import Theorems.hex_15.hex_65.Thm_GroundTheory_Automorphic_Reduction_isCompact_siegelSet_part

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped NumberField.AdeleRing RestrictedProduct
open GroundTheory.Global GroundTheory.Global.IdeleGroup
open MeasureTheory
open scoped Pointwise ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.Reduction
theorem _root_.solution {ω : Set (AdelicGLn.AdelicGL K n)} (hω : IsCompact ω) (t : ℝ) :
    MeasurableSet (siegelSet n ω t) := by
  have h : siegelSet n ω t = ⋃ N : ℕ,
      (fun p : AdelicGLn.AdelicGL K n × (Fin n → {r : ℝ // 0 < r}) × AdelicGLn.AdelicGL K n =>
        p.1 * diagUnits n (fun i => posIdele (K := K) (p.2.1 i).1 (p.2.1 i).2) * p.2.2) ''
        (ω ×ˢ ({r | (∀ i j : Fin n, (j : ℕ) = i + 1 → t * (r j).1 ≤ (r i).1)} ∩
          Set.pi univ fun _ => {r : {r : ℝ // 0 < r} | r.1 ∈ Icc ((N : ℝ) + 1)⁻¹ ((N : ℝ) + 1)}) ×ˢ
            (maxCompact (K := K) (n := n) : Set (AdelicGLn.AdelicGL K n))) := by
    ext g
    constructor
    · rintro ⟨b, hb, _, ⟨r, hr, hratio, rfl⟩, k, hk, rfl⟩

      obtain ⟨N, hN⟩ := exists_nat_ge (∑ i, (r i + (r i)⁻¹))
      refine mem_iUnion.2 ⟨N, (b, fun i => ⟨r i, hr i⟩, k), ⟨hb, ⟨hratio, fun i _ => ⟨?_, ?_⟩⟩, hk⟩, rfl⟩
      · have h1 : (r i)⁻¹ ≤ N := le_trans (le_add_of_nonneg_left (hr i).le)
          ((Finset.single_le_sum (f := fun i => r i + (r i)⁻¹)
            (fun j _ => add_nonneg (hr j).le (inv_pos.2 (hr j)).le) (Finset.mem_univ i)).trans hN)
        rw [inv_le_comm₀ (by positivity) (hr i)]
        linarith
      · have h1 : r i ≤ N := le_trans (le_add_of_nonneg_right (inv_pos.2 (hr i)).le)
          ((Finset.single_le_sum (f := fun i => r i + (r i)⁻¹)
            (fun j _ => add_nonneg (hr j).le (inv_pos.2 (hr j)).le) (Finset.mem_univ i)).trans hN)
        show r i ≤ (N : ℝ) + 1
        linarith
    · intro hg
      obtain ⟨N, p, ⟨hb, ⟨hratio, -⟩, hk⟩, rfl⟩ := mem_iUnion.1 hg
      exact ⟨p.1, hb, _, ⟨fun i => (p.2.1 i).1, fun i => (p.2.1 i).2, hratio, rfl⟩, p.2.2, hk, rfl⟩
  rw [h]
  exact MeasurableSet.iUnion fun N => (isCompact_siegelSet_part hω t N).isClosed.measurableSet
end GroundTheory.Automorphic.Reduction
