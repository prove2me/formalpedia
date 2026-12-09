-- Prove2me | Theorems.hex_46.hex_b0.Thm_Formalism_L2_Ker_joinCol_move
-- name    : Formalism.L2.Ker.joinCol_move
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T19:04:10.38557+00:00
-- url     : https://prove2.me/theorems/46b0483a-cdb2-5c16-886b-62456274c7ba
-- title:
--   Ker: join Col move
-- statement:
--   The Ker construction uses the join Col move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/KerHypAll.lean#L607-L658
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/KerHypAll.lean#L607-L658

import Mathlib
import Definitions.hex_1a.hex_8e.Def_Formalism_LocalToGlobal_KernelLattices_KerHypAll
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Definitions.hex_f1.hex_a1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivConcrete
import Definitions.hex_c2.hex_33.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RatKDeg
import Definitions.hex_9f.hex_ff.Def_Formalism_LocalToGlobal_Columns_ChainLawXiF
import Definitions.hex_11.hex_13.Def_Formalism_LocalToGlobal_Columns_ChainLawPsi
import Definitions.hex_71.hex_25.Def_Formalism_LocalToGlobal_Columns_ChainLawTw
import Definitions.hex_17.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerHypAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.Ker.joinCol_move {n' c' n c : ℕ} (hc' : c' = 1) {ri : Sp E (n' + c') ≃ₗ[E] Sp E (n' + c')} (hri : Loc.R1cond E n' c' ri)
    {gi : Sp E n' ≃ₗ[E] Sp E n'} (hxi : ∀ x, ri (Loc.inX E n' c' x) = Loc.inX E n' c' (gi x))
    {rc : Sp E (n + c) ≃ₗ[E] Sp E (n + c)} {g : Sp E n ≃ₗ[E] Sp E n} (hxc : ∀ x, rc (Loc.inX E n c x) = Loc.inX E n c (g x))
    (x₀ : HomE E n' n) (y' : Sp E n) :
    (joinCol (g.toLinearMap ∘ₗ x₀ ∘ₗ gi.toLinearMap) (g y') : HomE E (n' + c') (n + c)) =
      rc.toLinearMap ∘ₗ joinCol x₀ y' ∘ₗ ri.toLinearMap := by sorry
