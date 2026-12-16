-- Prove2me | Theorems.hex_1f.hex_6d.Thm_ChannelLinearity_idTensorSuperop_krausApply_sum
-- name    : ChannelLinearity.idTensorSuperop_krausApply_sum
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T04:38:15.158046+00:00
-- url     : https://prove2.me/theorems/1f6d67dd-c382-591b-b244-6a71dd81dbf2
-- title:
--   A reference-extended Kraus map is additive over finite sums
-- statement:
--   Let $K=(K_j)_{j<m}$ be Kraus operators from a register $I$ to a register $O$, acting as
--   $\mathcal{E}(\rho)=\sum_j K_j\rho K_j^{\dagger}$, and extend $\mathcal{E}$ by an inert reference
--   register $I$. The extended map is additive over arbitrary finite sums of inputs:
--   $$ (\mathrm{id}\otimes\mathcal{E})\Bigl(\sum_{k\in s} X_k\Bigr)
--      \;=\; \sum_{k\in s}(\mathrm{id}\otimes\mathcal{E})(X_k). $$
--   This is not automatic in this development: a superoperator is modelled as a bare function between
--   matrix spaces, carrying no linearity, so additivity must be established for the particular map.
-- source:
--   Extracted from the proof of QAlgorithms.Papers.Independent.Intake100.P57.choi_diamond_bound. A Superop in this development is a bare function between matrix spaces and carries no linearity, so additivity is a property of the particular map.

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_d7.hex_72.Def_QAlgorithms_Defs_QuantumInformation
import Definitions.hex_b7.hex_81.Def_QAlgorithms_Papers_Independent_Information100_P34

set_option autoImplicit false

open QAlgorithms
open QAlgorithms.Papers.Independent.Information100.P34 (choi)
open scoped Matrix ComplexConjugate Kronecker ComplexOrder MatrixOrder NNReal

noncomputable section

namespace ChannelLinearity

/-- A Kraus map extended by a reference register is additive over finite sums of inputs. -/
theorem idTensorSuperop_krausApply_sum {I O : Type*} [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] {m : ℕ} {K' : Type*} (K : Fin m → Matrix O I ℂ)
    (s : Finset K') (f : K' → Matrix (I × I) (I × I) ℂ) :
    idTensorSuperop (R := I) (krausApply K) (∑ k ∈ s, f k)
      = ∑ k ∈ s, idTensorSuperop (R := I) (krausApply K) (f k) := by
  sorry

end ChannelLinearity
