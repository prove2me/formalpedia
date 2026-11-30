-- Prove2me | solution 1 for GlobalTheory.TypeOrthogonality.inv_mem_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:10:56.315134+00:00
-- url     : https://prove2.me/submissions/83888a9b-cff8-4cfa-b6a5-2d1684d0b811

import Mathlib
import Definitions.hex_44.hex_87.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockSplitAll
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_5b.hex_86.Def_Formalism_LocalToGlobal_GaloisLevelStructure_Checks
import Definitions.hex_d4.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypeOrthOfAvTied

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.TypeOrthogonality
open ComplexConjugate NumberField Formalism.L2 ReciprocityTheory.Aut Formalism.AUTREP
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
  {W : Type} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (GQ L n) W} {B : (GAf L n → W) →ₗ⋆[ℂ] (GAf L n → W) →ₗ[ℂ] ℂ}
namespace GlobalTheory.TypeOrthogonality
theorem _root_.solution {N : ℕ} {κ : GAf L n} (hκ : NG.Cong L n N κ) : κ⁻¹ ∈ Umax L n :=
  (Umax L n).inv_mem hκ.1
end GlobalTheory.TypeOrthogonality
