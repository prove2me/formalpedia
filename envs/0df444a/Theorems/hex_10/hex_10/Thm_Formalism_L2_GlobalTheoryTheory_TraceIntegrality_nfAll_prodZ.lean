-- Prove2me | Theorems.hex_10.hex_10.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_nfAll_prodZ
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.nfAll_prodZ
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:00:39.261304+00:00
-- url     : https://prove2.me/theorems/1010a757-6ab3-5426-96fb-9946de8c4da0
-- title:
--   Trace Integrality: nf All prod Z
-- statement:
--   The Trace Integrality construction uses the nf All prod Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PZBasis.lean#L242-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PZBasis.lean#L242-L269

import Mathlib
import Definitions.hex_51.hex_38.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColStd
import Definitions.hex_ff.hex_ac.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_KronDetScalar
import Definitions.hex_9d.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StandardSlopeBound_Inhabit
import Definitions.hex_9f.hex_71.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StandardSlopeBound_GramMatrixDuality
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_87.hex_03.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PZBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module MvPolynomial
open scoped Matrix TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions.flipTwoThree Formalism.GradedWeylDivisibility
open Formalism.REAL (fockF)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (lam : ι → DomWeight n) {r : ι → ℕ}
  (e : ∀ τ, Basis (Fin (r τ)) ℤ (weyl ℤ n n le_rfl (lam τ).natW))

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.nfAll_prodZ (I I' : ∀ τ, Fin (r τ)) :
    (nfAll lam (MvPolynomial.map (Int.castRingHom ℂ) (prodZ lam e I')) (MvPolynomial.map (Int.castRingHom ℂ) (prodZ lam e I))).re =
    ∏ τ, ((stdGram (lam τ).natW (e τ) (I τ) (I' τ) : ℚ) : ℝ) := by sorry
