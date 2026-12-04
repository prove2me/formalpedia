-- Prove2me | solution 1 for Formalism.L2.Col.brp_starLat_toAdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:22:28.066389+00:00
-- url     : https://prove2.me/submissions/48a26f7d-0e3e-444c-a1ee-f468ae88a485

import Mathlib
import Definitions.hex_31.hex_ad.Def_Formalism_LocalToGlobal_Columns_SummandSlopeOfThreeLemmas
import Definitions.hex_81.hex_52.Def_Formalism_LocalToGlobal_Columns_BzdConjTTranspose
import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_5d.hex_83.Def_Formalism_MonomialMeanResidues_ZerosPerVariable
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_92.hex_93.Def_Formalism_LocalToGlobal_Columns_BrpStarLatLattice
import Theorems.hex_d1.hex_8e.Thm_Formalism_L2_Col_mem_starLat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HN Formalism.HermitianLatticesTheory
variable (K : Type) [Field K] [NumberField K] [StarRing K] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (N : Submodule (𝓞 K) (Fin n → K)) :
    (starLat K N).toAddSubgroup = N.toAddSubgroup.map (starAddEquiv : (Fin n → K) ≃+ (Fin n → K)).toAddMonoidHom := by
  ext x
  rw [Submodule.mem_toAddSubgroup, mem_starLat, AddSubgroup.mem_map]
  constructor
  · intro h
    exact ⟨star x, h, star_star x⟩
  · rintro ⟨y, hy, rfl⟩
    show star (star y) ∈ N
    rwa [star_star]
end Formalism.L2.Col
