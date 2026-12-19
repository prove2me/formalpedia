-- Prove2me | Theorems.hex_0c.hex_a3.Thm_GlobalTheory_T_card_galoisInvariants_ordinaryRankTwo_mod_pow_bounded
-- name    : GlobalTheory.T.card_galoisInvariants_ordinaryRankTwo_mod_pow_bounded
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T15:13:03.525151+00:00
-- url     : https://prove2.me/theorems/0ca32cc2-4e35-5bb5-a077-ec5f8f55ddc9
-- title:
--   T: card galois Invariants ordinary Rank Two mod pow bounded
-- statement:
--   The T construction uses the card galois Invariants ordinary Rank Two mod pow bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CardGaloisInvariantsOrdinaryRankTwoModPowBoundedStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CardGaloisInvariantsOrdinaryRankTwoModPowBoundedStatement.lean#L10-L11

import Mathlib
import Definitions.hex_c8.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardGaloisInvariantsOrdinaryRankTwoModPowBounded
import Mathlib
import Definitions.hex_33.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousMatQApply
import Definitions.hex_59.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SelNZero
import Definitions.hex_58.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardGaloisInvariantsOrdinaryRankTwoModPowBoundedStatement
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_a6.hex_c8.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_H0
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.Ord2.GwIneq
open scoped Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.card_galoisInvariants_ordinaryRankTwo_mod_pow_bounded : ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (e : ℕ) (S : Finset Pl) (A : ValuationSubring Ω) (W : R2 Ω l), Nf e S A W → ∀ (c : Coef l) (hint : ∀ s i j, mat W s i j ∈ c.O) (hN : ∀ a ∈ NS Ω (S : Set Pl), W a = 1), ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → Nat.card (H0 (rhoS c n W hint S hN)) ≤ C := by sorry
