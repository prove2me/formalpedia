-- Prove2me | Theorems.hex_21.hex_52.Thm_P2M_GlobalTheory_ProjColim_eval__sysPoly_eq_zero_iff_19ea2afa4066
-- name    : P2M_GlobalTheory_ProjColim_eval__sysPoly_eq_zero_iff_19ea2afa4066
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:14:25.629341+00:00
-- url     : https://prove2.me/theorems/21527723-4308-467c-b9a9-1643b72e6173
-- title:
--   P2 M Global Theory Proj Colim eval  sys Poly eq zero iff 19ea2afa4066: P2 M Global Theory Proj Colim eval  sys Poly eq zero iff 19ea2afa4066
-- statement:
--   The P2 M Global Theory Proj Colim eval  sys Poly eq zero iff 19ea2afa4066 construction uses the P2 M Global Theory Proj Colim eval  sys Poly eq zero iff 19ea2afa4066 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveEventuallyFilteredColimitAlgebra.lean#L19-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveEventuallyFilteredColimitAlgebra.lean#L19-L38

import Mathlib
import Definitions.hex_cc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZModTorsorIff
import Definitions.hex_27.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyFiniteBaseChangeFilteredColimitStatement
import Definitions.hex_fd.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialSystemEventuallySolvableColimitStatement
import Definitions.hex_7f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBaseChangeOfPresentationMatrixSplitStatement
import Definitions.hex_6a.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPresentationMatrixOfProjectiveBaseChangeStatement
import Definitions.hex_0a.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveEventuallyFilteredColimitAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ProjColim

theorem P2M_GlobalTheory_ProjColim_eval__sysPoly_eq_zero_iff_19ea2afa4066 {R B : Type} [CommRing R] [CommRing B] (φ : R →+* B) (n m : ℕ)
    (r : Fin m → Fin n → R) (x : (Fin n × Fin n) ⊕ (Fin n × Fin m) → B) :
    (∀ i, MvPolynomial.eval₂ φ x (sysPoly n m r i) = 0) ↔
      (∀ b l, ∑ a, φ (r b a) * x (.inl (a, l)) = 0) ∧
      (∀ a l, x (.inl (a, l)) = (if a = l then 1 else 0) + ∑ b, x (.inr (a, b)) * φ (r b l)) := by sorry

alias «GlobalTheory».«ProjColim».«eval₂_sysPoly_eq_zero_iff» := P2M_GlobalTheory_ProjColim_eval__sysPoly_eq_zero_iff_19ea2afa4066
