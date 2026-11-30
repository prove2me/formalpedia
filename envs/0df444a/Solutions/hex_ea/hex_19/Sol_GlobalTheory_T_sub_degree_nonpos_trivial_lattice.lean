-- Prove2me | solution 1 for GlobalTheory.T.sub_degree_nonpos_trivial_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:17:08.569878+00:00
-- url     : https://prove2.me/submissions/bbf5200f-430d-422a-8b55-e96c6baf73ea

import Mathlib
import Definitions.hex_0d.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubDegreeNonposTrivialLattice
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_38.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubDegreeNonposTrivialLatticeStatement
import Theorems.hex_02.hex_43.Thm_GlobalTheory_CompanionTheory_Ar_Crv_subDeg_le_zero_of_trivial


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Crv
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] (C : ACurve K) (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V] (n : ℕ) (b : Module.Basis (Fin n) K V) (L : C.I → AddSubgroup V) (W : Submodule K V), (∀ i, IsLatOf C i b (L i)) → subDeg C L W ≤ 0 := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Crv.subDeg_le_zero_of_trivial | exact GlobalTheory.CompanionTheory.Ar.Crv.subDeg_le_zero_of_trivial | (intros; apply GlobalTheory.CompanionTheory.Ar.Crv.subDeg_le_zero_of_trivial <;> assumption)
end _root_.GlobalTheory.T
