-- Prove2me | Theorems.hex_33.hex_53.Thm_GlobalTheory_LeviHC_CapAlg_core
-- name    : GlobalTheory.LeviHC.CapAlg.core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:45:27.337688+00:00
-- url     : https://prove2.me/theorems/335367c1-542b-5844-8cdc-75b7790d006a
-- title:
--   Cap Alg: core
-- statement:
--   The Cap Alg construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraCapelliUniformDiagonalBlocks.lean#L131-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraCapelliUniformDiagonalBlocks.lean#L131-L210

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_60.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutingMonicOperatorPolynomials
import Definitions.hex_04.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolyMapOfSum
import Definitions.hex_9a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalSpanAdjoinStatement
import Definitions.hex_b1.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraCapelliUniformDiagonalBlocks
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_4e.hex_f1.Thm_GlobalTheory_InertSign_core
import Theorems.hex_07.hex_6f.Thm_GlobalTheory_LeviHC_MidBlock_comm_qdet
import Theorems.hex_4e.hex_12.Thm_GlobalTheory_LeviHC_MidBlock_mem_stab
import Theorems.hex_5a.hex_de.Thm_GlobalTheory_LeviHC_MidBlock_qdet_map
import Theorems.hex_75.hex_84.Thm_GlobalTheory_QuadSymbol_NormIndex_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
noncomputable section
open GlobalTheory GlobalTheory.LeviHC GlobalTheory.LeviHC.CapAlg
open GlobalTheory.LeviHC.MidBlock (stab mem_stab comm_qdet qdet_map)

theorem GlobalTheory.LeviHC.CapAlg.core (M : Type) [AddCommGroup M] [Module ℂ M] (r m : ℕ) (X : Fin (r + m) → Fin (r + m) → Module.End ℂ M)
    (hX : Formalism.REAL.GlRel X) (M' K : Submodule ℂ M) (hM : ∀ i j, ∀ x ∈ M', X i j x ∈ M')
    (hup : ∀ (p : Fin r) (q : Fin m), ∀ x ∈ M', X (Fin.castAdd m p) (Fin.natAdd r q) x ∈ K)
    (hK1 : ∀ p q : Fin r, ∀ x ∈ K, X (Fin.castAdd m p) (Fin.castAdd m q) x ∈ K)
    (hK2 : ∀ p q : Fin m, ∀ x ∈ K, X (Fin.natAdd r p) (Fin.natAdd r q) x ∈ K)
    (Q : ℂ → Polynomial ℂ) (hQ : ∀ u, Q u ≠ 0) :
    ∃ q : ℂ → Polynomial ℂ, (∀ u, q u ≠ 0) ∧ ∀ v ∈ M', (∀ u, Polynomial.aeval (Formalism.REAL.qdet X u) (Q u) v = 0) →
      ∀ u, Polynomial.aeval (Formalism.REAL.qdet (fun p q : Fin r => X (Fin.castAdd m p) (Fin.castAdd m q)) u) (q u) v ∈ K ∧
        Polynomial.aeval (Formalism.REAL.qdet (fun p q : Fin m => X (Fin.natAdd r p) (Fin.natAdd r q)) u) (q u) v ∈ K := by sorry
