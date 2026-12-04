-- Prove2me | solution 1 for GlobalTheory.Mem.Fld.RayExp.pow_finrank_principal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:20:25.169863+00:00
-- url     : https://prove2.me/submissions/e350d92e-a257-4b6f-96f0-a52c1a71ff89

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_65.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeNormOfKummer
import Definitions.hex_4b.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PowEqPowIffModEqOfIsPrimitiveRoot
import Definitions.hex_0e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayClassFieldFinrankPowPrincipal
import Theorems.hex_6d.hex_da.Thm_GlobalTheory_Mem_Fld_RayExp_heckeIdeal_pow
import Theorems.hex_59.hex_bc.Thm_GlobalTheory_Mem_Fld_RayExp_heckeIdeal_pow_finrank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Fld
open scoped nonZeroDivisors IntermediateField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Fld GlobalTheory.Mem.Fld.RayExp
variable {K : Type} (L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
namespace GlobalTheory.Mem.Fld.RayExp
theorem _root_.solution : ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (𝔮 : Ideal (𝓞 K)), IsRayField K L 𝔮 → ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I 𝔮 →
      ∃ α β : 𝓞 K, RayPair 𝔮 α β ∧ I ^ Module.finrank K L * Ideal.span {β} = Ideal.span {α} := by
  intro K L _ _ _ _ _ 𝔮 ⟨hab, hun, _, hart⟩ I hI hc
  have hI0 : I ≠ 0 := hI
  refine (hart _ (pow_ne_zero _ hI0) hc.pow_left).1 fun χ => ?_
  rw [heckeIdeal_pow L χ hI0, heckeIdeal_pow_finrank L χ hun I hI0 hc]
end GlobalTheory.Mem.Fld.RayExp
