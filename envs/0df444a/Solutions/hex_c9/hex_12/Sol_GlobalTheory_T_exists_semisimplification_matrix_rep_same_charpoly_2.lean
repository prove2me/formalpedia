-- Prove2me | solution 2 for GlobalTheory.T.exists_semisimplification_matrix_rep_same_charpoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T22:22:30.736982+00:00
-- url     : https://prove2.me/submissions/4af39674-c6f6-4b20-8b1b-bf1a326b4772

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSemisimplificationMatrixRepSameCharpoly
import Mathlib
import Definitions.hex_d8.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlocksUnique
import Definitions.hex_50.hex_53.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LocAutHodgeTateWeightsLevelZeroDef
import Definitions.hex_88.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSemisimplificationMatrixRepSameCharpolyStatement
import Theorems.hex_c4.hex_9b.Thm_GlobalTheory_SemisimplificationExists_exists_semisimplification


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {Γ : Type} [Group Γ] {k : Type} [Field k] {a : ℕ} (ρ : Γ →* GL (Fin a) k), ∃ ρ' : Γ →* GL (Fin a) k, IsSSRep ρ' ∧ ρ.ker ≤ ρ'.ker ∧ ∀ g, (ρ' g : Matrix (Fin a) (Fin a) k).charpoly = (ρ g : Matrix (Fin a) (Fin a) k).charpoly := by
  first | exact @GlobalTheory.SemisimplificationExists.exists_semisimplification | exact GlobalTheory.SemisimplificationExists.exists_semisimplification | (intros; apply GlobalTheory.SemisimplificationExists.exists_semisimplification <;> assumption)
end _root_.GlobalTheory.T
