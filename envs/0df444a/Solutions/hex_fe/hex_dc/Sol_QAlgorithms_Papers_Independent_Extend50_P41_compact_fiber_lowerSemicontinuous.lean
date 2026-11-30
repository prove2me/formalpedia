-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P41.compact_fiber_lowerSemicontinuous
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:11:03.633324+00:00
-- url     : https://prove2.me/submissions/3e9326be-d473-4403-9b19-b13b2242e6df

import Definitions.hex_2a.hex_6b.Def_QAlgorithms_Papers_Independent_Extend50_P41
import Mathlib.Tactic

noncomputable section

open MeasureTheory Filter

open scoped Matrix ComplexOrder ENNReal Topology Matrix.Norms.Frobenius

namespace QAlgorithms.Papers.Independent.Extend50.P41

open QAlgorithms.Tomography (DensityOutcome)

attribute [local instance] Classical.propDecidable Classical.decEq

/-- PDF p.14, Lemma 4.3: the compact-fiber infimum of a jointly lower
semicontinuous function bounded below by finite c remains lower semicontinuous.
The space may be empty. EReal infima retain infinity. -/
theorem _root_.solution {X : Type*} [MetricSpace X] [CompactSpace X]
    (c : ℝ) (F : X × X → EReal) (hlower : ∀ z, (c : EReal) ≤ F z)
    (hF : LowerSemicontinuous F) :
    LowerSemicontinuous (fun x => ⨅ y, F (x,y))  := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro t
  have e : (fun x => ⨅ y, F (x,y)) ⁻¹' Set.Iic t = Prod.fst '' (F ⁻¹' Set.Iic t) := by
    ext x
    constructor
    · intro hx
      have hne : (Set.univ : Set X).Nonempty := ⟨x, trivial⟩
      have hg : LowerSemicontinuous (fun y => F (x,y)) := hF.comp (Continuous.prodMk_right x)
      obtain ⟨y, _, hy⟩ := (hg.lowerSemicontinuousOn Set.univ).exists_isMinOn hne isCompact_univ
      refine ⟨(x,y), ?_, rfl⟩
      have hx' : (⨅ y', F (x,y')) ≤ t := hx
      exact le_trans (le_iInf fun y' => hy (Set.mem_univ y')) hx'
    · rintro ⟨⟨a,b⟩, h, rfl⟩
      exact le_trans (iInf_le (fun y => F (a,y)) b) (show F (a,b) ≤ t from h)
  rw [e]
  exact (((hF.isClosed_preimage t).isCompact).image continuous_fst).isClosed


end QAlgorithms.Papers.Independent.Extend50.P41

end

