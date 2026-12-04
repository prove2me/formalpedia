-- Prove2me | Theorems.hex_3b.hex_fa.Thm_Formalism_L2_GlobalTheoryTheory_Br_gramOf_apply
-- name    : Formalism.L2.GlobalTheoryTheory.Br.gramOf_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:25:00.693025+00:00
-- url     : https://prove2.me/theorems/3bfaefae-80dd-5356-b261-00e82dcc2bb7
-- title:
--   Br: gram Of apply
-- statement:
--   The Br construction uses the gram Of apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/HformSmulRightB.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/HformSmulRightB.lean#L37-L40

import Definitions.hex_5d.hex_f5.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_RestrictionSymmetric
import Definitions.hex_32.hex_2c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_CTEqConjTranspose
import Definitions.hex_8d.hex_e5.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_HformSmulRightB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Matrix Formalism.UG
variable {A : Type} [CommRing A]

theorem Formalism.L2.GlobalTheoryTheory.Br.gramOf_apply {m n : Type} [Fintype m] [Fintype n] (σ : A →+* A) (M : Matrix m n A) (J : Matrix m m A) (a b : n) :
    ((M.map σ)ᵀ * J * M) a b = hform σ J (fun k => M k a) (fun k => M k b) := by sorry
