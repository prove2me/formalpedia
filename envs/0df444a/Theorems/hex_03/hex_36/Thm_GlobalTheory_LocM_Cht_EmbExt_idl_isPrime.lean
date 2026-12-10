-- Prove2me | Theorems.hex_03.hex_36.Thm_GlobalTheory_LocM_Cht_EmbExt_idl_isPrime
-- name    : GlobalTheory.LocM.Cht.EmbExt.idl_isPrime
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T13:58:03.491621+00:00
-- url     : https://prove2.me/theorems/0336d518-4efd-5c7e-83ce-f4e947a99273
-- title:
--   Emb Ext: idl is Prime
-- statement:
--   The Emb Ext construction uses the idl is Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartEmbeddingHolds.lean#L44-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartEmbeddingHolds.lean#L44-L47

import Mathlib
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankEqZeroIff
import Definitions.hex_c1.hex_b2.Def_ReciprocityTheory_GaloisValuations_GlobalB
import Definitions.hex_e4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartEmbeddingHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Pointwise
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Cht GlobalTheory.LocM.Cht.EmbExt

theorem GlobalTheory.LocM.Cht.EmbExt.idl_isPrime {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (A : ValuationSubring Ω) :
    (idl F A).IsPrime := by sorry
