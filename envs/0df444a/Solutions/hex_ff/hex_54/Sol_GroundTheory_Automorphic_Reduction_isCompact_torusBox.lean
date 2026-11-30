-- Prove2me | solution 1 for GroundTheory.Automorphic.Reduction.isCompact_torusBox
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:32:27.127992+00:00
-- url     : https://prove2.me/submissions/8deb02ef-471e-4c2b-a46b-df3025bc9ba5

import Mathlib
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_0b.hex_1b.Def_GroundTheory_AutomorphicForms_QuotientMeasure
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Theorems.hex_74.hex_d9.Thm_GroundTheory_Automorphic_Reduction_continuous_posIdele_subtype
import Theorems.hex_32.hex_91.Thm_GroundTheory_Automorphic_Reduction_continuous_diagUnits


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
open scoped Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.Reduction
theorem _root_.solution {L U : ℝ} (hL : 0 < L) :
    IsCompact ((fun r : Fin n → {r : ℝ // 0 < r} =>
      diagUnits n (fun i => posIdele (K := K) (r i).1 (r i).2)) ''
        (Set.pi univ fun _ => {r : {r : ℝ // 0 < r} | r.1 ∈ Icc L U})) := by
  refine IsCompact.image (isCompact_univ_pi fun _ => ?_) ((continuous_diagUnits n).comp
    (continuous_pi fun i => continuous_posIdele_subtype.comp (continuous_apply i)))
  rw [Subtype.isCompact_iff]
  have : Subtype.val '' {r : {r : ℝ // 0 < r} | r.1 ∈ Icc L U} = Icc L U := by
    ext x
    exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨⟨x, lt_of_lt_of_le hL hx.1⟩, hx, rfl⟩⟩
  rw [this]
  exact isCompact_Icc
end GroundTheory.Automorphic.Reduction
