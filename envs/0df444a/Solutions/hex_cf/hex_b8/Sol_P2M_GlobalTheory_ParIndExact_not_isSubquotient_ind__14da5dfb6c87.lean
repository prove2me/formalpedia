-- Prove2me | solution 1 for P2M_GlobalTheory_ParIndExact_not_isSubquotient_ind__14da5dfb6c87
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:18:43.075837+00:00
-- url     : https://prove2.me/submissions/51540cae-db2a-4ade-a05a-ccfbd60ecbfe

import Mathlib
import Definitions.hex_9b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIwVecTrivial
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Definitions.hex_74.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleSubquotientTwoBlockConstituents
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead GlobalTheory.ThetaGL GlobalTheory.TameIwahori ValuativeRel
open GlobalTheory GlobalTheory.ParIndExact
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {n : Type} [Fintype n] [DecidableEq n] {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
namespace GlobalTheory.ParIndExact
theorem _root_.solution (e : a ⊕ b ≃ n) {V U : Type} [AddCommGroup V] [Module ℂ V] [Subsingleton V]
    [AddCommGroup U] [Module ℂ U] (ρ : Representation ℂ (GL a k × GL b k) V)
    {π : Representation ℂ (GL n k) U} (hπ : π.IsIrreducible) : ¬ IsSubquotient π (ind₂ e ρ) := by
  rintro ⟨S, f, hf⟩
  haveI := nontrivial_of_irreducible hπ
  obtain ⟨x, y, hxy⟩ := exists_pair_ne U
  obtain ⟨x', rfl⟩ := hf x
  obtain ⟨y', rfl⟩ := hf y
  apply hxy
  congr 1
  apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
  funext g
  exact Subsingleton.elim _ _
end GlobalTheory.ParIndExact
