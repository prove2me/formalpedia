-- Prove2me | Theorems.hex_26.hex_e3.Thm_Formalism_L2_Ker_liftFr_smul
-- name    : Formalism.L2.Ker.liftFr_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:41:11.68997+00:00
-- url     : https://prove2.me/theorems/26e39a5e-66f0-5f9b-8e53-94219c12c14d
-- title:
--   Ker: lift Fr smul
-- statement:
--   The Ker construction uses the lift Fr smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/KerEquivFr.lean#L17-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/KerEquivFr.lean#L17-L43

import Mathlib
import Definitions.hex_50.hex_f4.Def_Formalism_LocalToGlobal_Columns_ChainInstY
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_d0.hex_de.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivFr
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

theorem Formalism.L2.Ker.liftFr_smul {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
    (d : DecoSet E n ST SG) (a : UF E n × GLG E n SG) (w : SG) :
    ∃ κ : ↥(GLint E n w.1), (a • d).1.liftFr w = a.1.1 * d.1.liftFr w * κ.1 ∧
      ∀ x ∈ stdAt E n w.1, redV w.1 (κ.1 x) = ((a.2 w)⁻¹ : GL (Fin n) (𝓞 E ⧸ w.1.asIdeal)).1.mulVec (redV w.1 x) := by sorry
