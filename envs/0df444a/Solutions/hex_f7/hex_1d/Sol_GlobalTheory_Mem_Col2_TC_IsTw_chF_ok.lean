-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.IsTw.chF_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T14:18:28.517483+00:00
-- url     : https://prove2.me/submissions/126a7d39-1d4f-49de-952f-74a2be7405ea

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_e7.hex_93.Def_Formalism_LocalToGlobal_Columns_KOneCharacterTrivialNearOne
import Definitions.hex_7a.hex_06.Def_Formalism_LocalToGlobal_Columns_UnfoldingNonvanishingDoubleCosetHolds
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_b1.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameHeckeCharLocalEqInvTypeCharacter
import Definitions.hex_09.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotMemVGsOfMemQE
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Theorems.hex_f4.hex_c2.Thm_GlobalTheory_Mem_Col2_TC_Q_notMem_of_ok
import Theorems.hex_05.hex_f3.Thm_Formalism_L2_Col_chF_ok_of_finIdx
import Theorems.hex_ee.hex_ec.Thm_Formalism_L2_Col_thetaOpen_finIdx
import Theorems.hex_75.hex_34.Thm_Formalism_L2_Col_thetaOpen_root
import Theorems.hex_e5.hex_26.Thm_Formalism_L2_Col_thetaOpen_twIdx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV
variable {B : Base} {X : PreX B.toPre} (I : TC B X)
variable {I}
namespace GlobalTheory.Mem.Col2.TC
namespace IsTw
theorem _root_.solution (ht : I.IsTw) (h : I.Ok) (W : Wts B.fields (B.primes X).Word B.R) (a : I.ι) (u : (B.primes X).Word) (j : ℕ) :
    (chF W I.sel (I.tup a) (I.idx a) u j).Ok := by
  have ho : ∀ b, ThetaOpen ((I.idx a).levQ j b) := by
    rw [(ht a).2]
    exact thetaOpen_twIdx I.Ch I.sel (I.tup a) (I.cst a) (h.idx_ok a).cst_ok (Q_notMem_of_ok h a) _ j
  exact chF_ok_of_finIdx W I.sel (I.tup a) _ (base_fields_primes_ok B X).1 u j
    (fun b P => thetaOpen_finIdx _ (ho b) P) (fun b c => thetaOpen_root _ (ho b) c)
end IsTw
end GlobalTheory.Mem.Col2.TC
