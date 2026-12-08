-- Prove2me | Theorems.hex_46.hex_82.Thm_GlobalTheory_Mem_Col2_TopCh_sm_of_lqPrinc
-- name    : GlobalTheory.Mem.Col2.TopCh.sm_of_lqPrinc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T05:46:07.216855+00:00
-- url     : https://prove2.me/theorems/4682c6a6-1315-5d49-ad10-d232524ad2f7
-- title:
--   Top Ch: sm of lq Princ
-- statement:
--   The Top Ch construction uses the sm of lq Princ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LastStepTwistLevelContainsPrincipalCongruence.lean#L29-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LastStepTwistLevelContainsPrincipalCongruence.lean#L29-L39

import Mathlib
import Definitions.hex_31.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NeZeroTop
import Definitions.hex_f2.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LastStepTwistLevelContainsPrincipalCongruence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TopCh GlobalTheory.Mem.ColAd Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TopCh
open GlobalTheory.TopStep
open GlobalTheory.Mem.Col2.PtExist (mat)
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable [StarRing E]

theorem GlobalTheory.Mem.Col2.TopCh.sm_of_lqPrinc {P : HeightOneSpectrum (𝓞 E)} {N c : ℕ} (hd : dep P c = WithZero.exp (-(N : ℤ))) {g : Sp E n ≃ₗ[E] Sp E n}
    (h : lqPrinc P N g) : Sm Valued.v (dep P c) (ratM P g - 1) := by sorry
