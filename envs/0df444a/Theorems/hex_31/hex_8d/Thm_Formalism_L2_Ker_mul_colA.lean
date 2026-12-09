-- Prove2me | Theorems.hex_31.hex_8d.Thm_Formalism_L2_Ker_mul_colA
-- name    : Formalism.L2.Ker.mul_colA
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T17:43:22.156017+00:00
-- url     : https://prove2.me/theorems/318dfb52-e849-5f26-afe0-08e663273fa8
-- title:
--   Ker: mul col A
-- statement:
--   The Ker construction uses the mul col A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/TopLawQ.lean#L41-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/TopLawQ.lean#L41-L49

import Mathlib
import Definitions.hex_f4.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_TopLawQ
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_4d.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MqRowSGUnif
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb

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
variable {k K : Type} [CommRing k] [Field K]

theorem Formalism.L2.Ker.mul_colA {r a b c : ℕ} (hb : r ≤ b) (P : Matrix (Fin a) (Fin b) k) (Q : Matrix (Fin b) (Fin c) k) (hQ : LLz r Q)
    (i : Fin a) (j : Fin c) (hj : j.1 < r) :
    (P * Q) i j = ∑ s : Fin r, P i (Fin.castLE hb s) * Q (Fin.castLE hb s) j := by sorry
