-- Prove2me | Theorems.hex_20.hex_ff.Thm_P2M_GlobalTheory_T_ker_rigExtMap_relFrob_le_range_rigOfOmega__9f7a565c24a4
-- name    : P2M_GlobalTheory_T_ker_rigExtMap_relFrob_le_range_rigOfOmega__9f7a565c24a4
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T01:33:59.942265+00:00
-- url     : https://prove2.me/theorems/20ffc6f9-c3c3-55d0-bf9b-e70e00d051c1
-- title:
--   P2 M Global Theory T ker rig Ext Map rel Frob le range rig Of Omega  9f7a565c24a4: P2 M Global Theory T ker rig Ext Map rel Frob le range rig Of Omega  9f7a565c24a4
-- statement:
--   The P2 M Global Theory T ker rig Ext Map rel Frob le range rig Of Omega  9f7a565c24a4 construction uses the P2 M Global Theory T ker rig Ext Map rel Frob le range rig Of Omega  9f7a565c24a4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerRigExtMapRelFrobLeRangeRigOfOmegaStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerRigExtMapRelFrobLeRangeRigOfOmegaStatement.lean#L9-L10

import Mathlib
import Definitions.hex_32.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerRigExtMapRelFrobLeRangeRigOfOmega
import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_36.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowFinrankCotangentLeFinrankFrobeniusKernelQuoti
import Definitions.hex_d0.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerRigExtMapRelFrobLeRangeRigOfOmegaStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_ker_rigExtMap_relFrob_le_range_rigOfOmega__9f7a565c24a4 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (h : (p : K) = 0) (G : PDivGroup p K), LinearMap.ker (rigExtMap (relFrob h G)) ≤ LinearMap.range (frobTwist h G).rigOfOmega := by sorry

alias «GlobalTheory».«T».«ker_rigExtMap_relFrob_le_range_rigOfOmega'» := P2M_GlobalTheory_T_ker_rigExtMap_relFrob_le_range_rigOfOmega__9f7a565c24a4
