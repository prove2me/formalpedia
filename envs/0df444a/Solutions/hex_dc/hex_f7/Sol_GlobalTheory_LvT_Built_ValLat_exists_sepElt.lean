-- Prove2me | solution 1 for GlobalTheory.LvT.Built.ValLat.exists_sepElt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:47:37.11975+00:00
-- url     : https://prove2.me/submissions/5825e833-6da9-44f0-be56-48a37c35e0df

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_04.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ConjugatePrimeBoundPointKernelOfCoefficientKerne
import Definitions.hex_4c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvTrKEmbGLApply
import Definitions.hex_30.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TilLatticesOfLevel
import Definitions.hex_9b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PlacesOverConjPrimes
import Definitions.hex_d5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulMemLocPOfVal
import Definitions.hex_28.hex_ac.Def_Formalism_LocalToGlobal_Columns_BtExistsSmulLeOfFg
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
import Definitions.hex_07.hex_55.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairBDual
import Definitions.hex_76.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemClosureIff
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.ValLat
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem.Col2
open Formalism.MainNotions.product_first_zeroth_parts (Ow blk IntSpan)
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST : Finset (HeightOneSpectrum (𝓞 E))}
namespace GlobalTheory.LvT.Built.ValLat
theorem _root_.solution (h : ∀ P ∈ ST, ∀ Q ∈ ST, Q ≠ conjPrime₂ P) : ∃ a, SepElt ST a := by
  classical
  have hex : ∀ P : ST, ∃ a : 𝓞 E, a ∈ (conjPrime₂ P.1).asIdeal ∧ ∀ Q : ST, a ∉ Q.1.asIdeal := by
    intro P
    by_contra H
    push Not at H
    have hsub : ((conjPrime₂ P.1).asIdeal : Set (𝓞 E)) ⊆ ⋃ Q ∈ (↑(Finset.univ : Finset ST) : Set ST), (Q.1.asIdeal : Set (𝓞 E)) := by
      intro a ha
      obtain ⟨Q, hQ⟩ := H a ha
      exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_univ Q)) hQ
    obtain ⟨Q, -, hQ⟩ := (Ideal.subset_union_prime P P (fun Q _ _ _ => Q.1.isPrime)).1 hsub
    exact h P.1 P.2 Q.1 Q.2 (HeightOneSpectrum.ext ((conjPrime₂ P.1).isMaximal.eq_of_le Q.1.isPrime.ne_top hQ).symm)
  choose a ha ha' using hex
  refine ⟨∏ P, a P, fun P => ?_, fun P hm => ?_⟩
  · exact (mem_conjP P.1 _).1 (Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem a (Finset.mem_univ P)) (ha P))
  · obtain ⟨Q, -, hQ⟩ := (Ideal.IsPrime.prod_mem_iff (hp := P.1.isPrime)).1 hm
    exact ha' Q P hQ
end GlobalTheory.LvT.Built.ValLat
