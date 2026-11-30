-- Prove2me | Theorems.hex_15.hex_65.Thm_GroundTheory_Automorphic_Reduction_isCompact_siegelSet_part
-- name    : GroundTheory.Automorphic.Reduction.isCompact_siegelSet_part
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:06:24.342434+00:00
-- url     : https://prove2.me/theorems/1565eb8b-a79a-5006-9e92-50ef767e7e0a
-- title:
--   Reduction: is Compact siegel Set part
-- statement:
--   The Reduction construction uses the is Compact siegel Set part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Reduction.lean#L123-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Reduction.lean#L123-L146

import Mathlib
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_39.hex_12.Def_GroundTheory_AutomorphicForms_ReductionSplitting
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_0d.hex_82.Def_GroundTheory_AutomorphicForms_ReductionLocalVolume
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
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

theorem GroundTheory.Automorphic.Reduction.isCompact_siegelSet_part {ω : Set (AdelicGLn.AdelicGL K n)} (hω : IsCompact ω) (t : ℝ)
    (N : ℕ) :
    IsCompact ((fun p : AdelicGLn.AdelicGL K n × (Fin n → {r : ℝ // 0 < r}) × AdelicGLn.AdelicGL K n =>
      p.1 * diagUnits n (fun i => posIdele (K := K) (p.2.1 i).1 (p.2.1 i).2) * p.2.2) ''
        (ω ×ˢ ({r | (∀ i j : Fin n, (j : ℕ) = i + 1 → t * (r j).1 ≤ (r i).1)} ∩
          Set.pi univ fun _ => {r : {r : ℝ // 0 < r} | r.1 ∈ Icc ((N : ℝ) + 1)⁻¹ ((N : ℝ) + 1)}) ×ˢ
            (maxCompact (K := K) (n := n) : Set (AdelicGLn.AdelicGL K n)))) := by sorry
