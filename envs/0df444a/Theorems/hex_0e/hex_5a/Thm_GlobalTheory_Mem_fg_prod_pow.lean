-- Prove2me | Theorems.hex_0e.hex_5a.Thm_GlobalTheory_Mem_fg_prod_pow
-- name    : GlobalTheory.Mem.fg_prod_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T05:31:12.711517+00:00
-- url     : https://prove2.me/theorems/0e5a3a65-ed37-5199-9e1a-54f0ebd52f29
-- title:
--   Mem: fg prod pow
-- statement:
--   The Mem construction uses the fg prod pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFinsetTypeNormPrincipal.lean#L51-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFinsetTypeNormPrincipal.lean#L51-L59

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_64.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubmoduleEqSpanOfPowEqSpanPow
import Definitions.hex_3d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProdNormEmbeddingsEqAbsNorm
import Definitions.hex_7c.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinsetTypeNormPrincipal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Mem

theorem GlobalTheory.Mem.fg_prod_pow {R K ι : Type} [CommRing R] [CommRing K] [Algebra R K]
    (s : Finset ι) (I : ι → Submodule R K) (r : ι → ℕ) (h : ∀ i, (I i).FG) :
    (∏ i ∈ s, I i ^ r i).FG := by sorry
