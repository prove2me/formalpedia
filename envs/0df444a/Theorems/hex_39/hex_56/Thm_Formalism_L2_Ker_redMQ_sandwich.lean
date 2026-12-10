-- Prove2me | Theorems.hex_39.hex_56.Thm_Formalism_L2_Ker_redMQ_sandwich
-- name    : Formalism.L2.Ker.redMQ_sandwich
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T17:43:25.73511+00:00
-- url     : https://prove2.me/theorems/3956b034-0efb-5055-a1dd-c025b508af05
-- title:
--   Ker: red MQ sandwich
-- statement:
--   The Ker construction uses the red MQ sandwich property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/TopLawQ.lean#L208-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/TopLawQ.lean#L208-L219

import Mathlib
import Definitions.hex_f4.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_TopLawQ
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_4d.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MqRowSGUnif
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E))

theorem Formalism.L2.Ker.redMQ_sandwich {a b : ℕ} {f : Sp E a ≃ₗ[E] Sp E a} (hf : f ∈ GLint E a P) (g : Sp E b ≃ₗ[E] Sp E b)
    (A : Matrix (Fin b) (Fin b) (𝓞 E ⧸ P.asIdeal))
    (hA : ∀ v ∈ stdAt E b P, redV P (g v) = A.mulVec (redV P v))
    (y : HomE E a b) (hy : ∀ s l, IntAt P (y (Pi.single s 1) l)) :
    redMQ P (g.toLinearMap ∘ₗ y ∘ₗ f.toLinearMap) = A * redMQ P y * redMQ P f.toLinearMap := by sorry
