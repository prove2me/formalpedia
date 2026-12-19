-- Prove2me | solution 1 for UpperTheory.V.Cj.partH_of_ss
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T00:42:08.443713+00:00
-- url     : https://prove2.me/submissions/184286a4-96aa-4497-b883-37bef25222fd

import Definitions.hex_3d.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_PairFactsAlt
import Definitions.hex_cd.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_ConjugateCuspidalReps_IsConjRepRefl
import Definitions.hex_71.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_PartHOfSs
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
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
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af UpperTheory.V.Lit UpperTheory.V.Lit.Geo UpperTheory.V.Lit.Bor
open scoped TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Cj
namespace UpperTheory.V.Cj
theorem _root_.solution (hB : ExactSub) (h : PartHss) : PartH := by
  intro E _ _ _ a ha Ξ m hm q
  obtain ⟨M, h1, h2, h3, h4, h5⟩ := h E a ha Ξ m hm q
  obtain ⟨B, b1, b2⟩ := hB E a Ξ q
  obtain ⟨N, n1, n2, n3, n4⟩ := h4 (M ⊓ B) inf_le_left fun x ω hω => ⟨h1 x ω hω.1, b2 x ω hω.2⟩
  refine ⟨N, n2, fun ω hω => h2 ω (n1 hω), fun ω hω => h3 ω (n1 hω), fun ω hω he => ?_, fun α a1 a2 a3 => ?_⟩
  · exact (Submodule.mem_bot ℂ).1 (n3 ▸ (⟨⟨n1 hω, (b1 ω).2 he⟩, hω⟩ : ω ∈ M ⊓ B ⊓ N))
  · obtain ⟨ω, hω, he⟩ := h5 α a1 a2 a3
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (n4.ge hω)
    refine ⟨z, hz, (b1 _).1 ?_⟩
    have e : α - z = α - (y + z) + y := by abel
    rw [e]
    exact B.add_mem ((b1 _).2 he) hy.2
end UpperTheory.V.Cj
