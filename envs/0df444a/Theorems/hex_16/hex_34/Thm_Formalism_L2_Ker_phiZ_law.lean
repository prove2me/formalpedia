-- Prove2me | Theorems.hex_16.hex_34.Thm_Formalism_L2_Ker_phiZ_law
-- name    : Formalism.L2.Ker.phiZ_law
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T17:42:22.668608+00:00
-- url     : https://prove2.me/theorems/1634aee7-d81f-58e6-a18d-5893cb7f3a55
-- title:
--   Ker: phi Z law
-- statement:
--   The Ker construction uses the phi Z law property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/TopLawQ.lean#L70-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/TopLawQ.lean#L70-L88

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

theorem Formalism.L2.Ker.phiZ_law (ξ : kˣ →* Kˣ) {r a b : ℕ} (ha : r ≤ a) (hb : r ≤ b) (A Ai : Matrix (Fin a) (Fin a) k) (B Bi : Matrix (Fin b) (Fin b) k)
    (hA : LLz r A) (hAi : LLz r Ai) (hB : LLz r B) (hBi : LLz r Bi) (h1 : Ai * A = 1) (h2 : B * Bi = 1) (M : Matrix (Fin a) (Fin b) k) :
    phiZ ξ ha hb (A * M * B) = xiZ ξ (A.submatrix (Fin.castLE ha) (Fin.castLE ha)).det *
      xiZ ξ (B.submatrix (Fin.castLE hb) (Fin.castLE hb)).det * phiZ ξ ha hb M := by sorry
