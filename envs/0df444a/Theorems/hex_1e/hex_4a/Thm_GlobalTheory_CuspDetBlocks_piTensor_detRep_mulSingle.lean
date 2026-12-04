-- Prove2me | Theorems.hex_1e.hex_4a.Thm_GlobalTheory_CuspDetBlocks_piTensor_detRep_mulSingle
-- name    : GlobalTheory.CuspDetBlocks.piTensor_detRep_mulSingle
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:24:38.241791+00:00
-- url     : https://prove2.me/theorems/1e4ad0d4-5924-534e-83ee-b7caf3dcb62f
-- title:
--   Cusp Det Blocks: pi Tensor det Rep mul Single
-- statement:
--   The Cusp Det Blocks construction uses the pi Tensor det Rep mul Single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericSubquotientPrincipalSeries.lean#L63-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericSubquotientPrincipalSeries.lean#L63-L78

import Mathlib
import Definitions.hex_99.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsGenericIffIsGenericFor_8a4406ca3ef79c9c
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_df.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericSubquotientPrincipalSeries
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.CuspDetBlocks
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.CuspRep GlobalTheory.Whittaker

theorem GlobalTheory.CuspDetBlocks.piTensor_detRep_mulSingle {k : Type} [Field k] {c : ℕ} (d : Fin c → ℕ) (χ : Fin c → kˣ →* ℂˣ) (a : Fin c)
    (u : GL (Fin (d a)) k) (hu : u ∈ unipB k (Fin (d a))) (v : PiTensorProduct ℂ fun _ : Fin c => ℂ) :
    piTensor (fun b => detRep (Fin (d b)) (χ b)) (Pi.mulSingle a u) v = v := by sorry
