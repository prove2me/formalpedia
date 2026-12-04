-- Prove2me | Theorems.hex_1e.hex_49.Thm_Formalism_L2_Ker_TE_atZero_prodX
-- name    : Formalism.L2.Ker.TE.atZero_prodX
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:16:37.976273+00:00
-- url     : https://prove2.me/theorems/1e49b673-8947-511d-a8fe-464cbca784e3
-- title:
--   TE: at Zero prod X
-- statement:
--   The TE construction uses the at Zero prod X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThetaLocalEquivalence/AtZeroCompProdX.lean#L60-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThetaLocalEquivalence/AtZeroCompProdX.lean#L60-L72

import Mathlib
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_49.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BlockShape
import Definitions.hex_b0.hex_cf.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_AtZeroCompProdX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.TE
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
variable {ι : Type} [Fintype ι] {a b : ℕ}

theorem Formalism.L2.Ker.TE.atZero_prodX (G : VCx ι a b → ℂ) (hG : ContDiff ℂ ⊤ G) {k : ℕ} (r : Fin k → DVar ι a b) :
    atZero G (∏ j, X (r j)) = iteratedFDeriv ℂ k G 0 (fun j => coordX (r j)) := by sorry
