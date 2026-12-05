-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.GLev0.levelTwistPrimes_stepZero_character_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:49:32.353162+00:00
-- url     : https://prove2.me/submissions/520903e0-b256-41b2-a142-a68dccffc895

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_95.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelTwistPrimesStepZeroCharacterEqOne
import Theorems.hex_d4.hex_16.Thm_GlobalTheory_Mem_Col2_TC_GLev0_notMem_twistPrimes_initialTuple

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.UG.P Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.LevRead Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.GLev0
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
variable {B : Base} {X : PreX B.toPre}
variable (I : TC B X)
namespace GlobalTheory.Mem.Col2.TC.GLev0
theorem _root_.solution (hI : I.Ok) (u : B.Word) (b : (I.stp u I.mu0 0).β)
    (g : (levQAt I.sel (I.tup I.mu0) (I.idx I.mu0) (I.Tp I.mu0) 0 b).grp) :
    (levQAt I.sel (I.tup I.mu0) (I.idx I.mu0) (I.Tp I.mu0) 0 b).chr g = 1 := by
  haveI : IsEmpty (QE I.sel (I.tup I.mu0 : Chr B.fields.F B.fields.E B.fields.K)) := ⟨fun P => notMem_twistPrimes_initialTuple I P.1 P.2⟩
  rw [LevQFam.chr, piChar, Finset.univ_eq_empty, Finset.prod_empty]
  rfl
end GlobalTheory.Mem.Col2.TC.GLev0
