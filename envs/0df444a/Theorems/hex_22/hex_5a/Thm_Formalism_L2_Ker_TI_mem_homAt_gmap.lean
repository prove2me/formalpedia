-- Prove2me | Theorems.hex_22.hex_5a.Thm_Formalism_L2_Ker_TI_mem_homAt_gmap
-- name    : Formalism.L2.Ker.TI.mem_homAt_gmap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:28:22.621208+00:00
-- url     : https://prove2.me/theorems/225a28a3-2cb4-5e95-a130-1990a84fb642
-- title:
--   TI: mem hom At gmap
-- statement:
--   The TI construction uses the mem hom At gmap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/HermitianHalfLattice/MemHalfBOEquiv.lean#L102-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/HermitianHalfLattice/MemHalfBOEquiv.lean#L102-L106

import Mathlib
import Definitions.hex_75.hex_9d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_HermitianHalfLattice_ConjHSymmApply
import Definitions.hex_1f.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivGen
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_33.hex_e6.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_HermitianHalfLattice_MemHalfBOEquiv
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
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.TI
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
variable {E : Type} [Field E] [NumberField E] [StarRing E] {a b : ℕ}

theorem Formalism.L2.Ker.TI.mem_homAt_gmap (S : Finset (HeightOneSpectrum (𝓞 E))) (γ : Sp E a ≃ₗ[E] Sp E a) (γ' : Sp E b ≃ₗ[E] Sp E b)
    (N : Submodule (𝓞 E) (Sp E a)) (N' : Submodule (𝓞 E) (Sp E b)) (y : HomE E a b) :
    y ∈ homAt S (gmap γ N) (gmap γ' N') ↔ (conjH γ γ').symm y ∈ homAt S N N' := by sorry
