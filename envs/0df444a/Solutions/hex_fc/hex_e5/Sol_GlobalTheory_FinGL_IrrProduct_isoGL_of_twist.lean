-- Prove2me | solution 1 for GlobalTheory.FinGL.IrrProduct.isoGL_of_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:53:51.03437+00:00
-- url     : https://prove2.me/submissions/646ed518-f60a-4f71-803e-0b9761629b3a

import Mathlib
import Definitions.hex_b2.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockProductIsomorphism
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_bf.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockDiagActEq
import Definitions.hex_7f.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsSimpleModuleOfFinrankEnd
import Definitions.hex_e8.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInjectiveKernelCoindIntertwiningMapStatement
import Definitions.hex_f0.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroCoindIntertwinerOfDoubleCosetStatement
import Definitions.hex_d9.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPermMatrixRepParabolicDoubleCosetStatement
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalLeviDatumPermBlocksMatchStatement
import Definitions.hex_65.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivOfNeZeroMapIsotypicSumOfCopiesStatement
import Definitions.hex_f0.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockGLHomConjPermMatrixOfBlocksMatchStatement
import Definitions.hex_c8.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroIntertwiningOfCommutingIsotypicFactoStatement
import Definitions.hex_8c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPermOfBlockSizeBijectionStatement
import Definitions.hex_c9.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviGeneratedCommutingBlockGLStatement
import Definitions.hex_2b.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalOfIrr
import Theorems.hex_a3.hex_2f.Thm_GlobalTheory_FinGL_IrrProduct_isotypic_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_75.hex_f9.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockProductIsomorphism_isoGL_iff
import Theorems.hex_34.hex_fc.Thm_GlobalTheory_T_blockGLHom_conj_permMatrix_of_blocks_match
import Theorems.hex_bd.hex_fe.Thm_GlobalTheory_T_equiv_of_ne_zero_map_isotypicSumOfCopies


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.Parabolic GlobalTheory.IndefiniteRowSideFullHecke.BlockProductIsomorphism
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.IrrProduct
variable {F : Type} [Field F] {r : ℕ} {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
variable {d d' d'' : ℕ} {W W' W'' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  [AddCommGroup W''] [Module ℂ W''] {ρ : Representation ℂ (GL (Fin d) F) W}
  {ρ' : Representation ℂ (GL (Fin d') F) W'} {ρ'' : Representation ℂ (GL (Fin d'') F) W''}
namespace GlobalTheory.FinGL.IrrProduct
theorem _root_.solution [Finite F] {b b' : Fin r → ℕ} {σ : Representation ℂ (blockTri (κ := F) b) V}
    {σ' : Representation ℂ (blockTri (κ := F) b') V'} {w : Equiv.Perm (Fin r)}
    (hw : ∀ i j : Fin r, b i = b j ↔ b' (w i) = b' (w j)) {T : V →ₗ[ℂ] V'} (hT : T ≠ 0)
    (ht : ∀ (p : blockTri (κ := F) b) (p' : blockTri (κ := F) b'),
      (p' : GL (Fin r) F) * permGL F w = permGL F w * (p : GL (Fin r) F) → σ' p' ∘ₗ T = T ∘ₗ σ p)
    (i : Fin r) (hf : IsFactor b σ (b i) ρ) (hf' : IsFactor b' σ' (b' (w i)) ρ') : IsoGL ρ ρ' := by
  obtain ⟨hi, hc, hs⟩ := hf
  obtain ⟨hi', hc', hs'⟩ := hf'
  obtain ⟨h1, h2⟩ := GlobalTheory.T.blockGLHom_conj_permMatrix_of_blocks_match F r b b' w hw i
  obtain rfl : d = d' := hc.symm.trans (h1.trans hc')
  obtain ⟨π, hπ⟩ := h2 d hc hc'
  let τ' : Representation ℂ (GL (Fin d) F) V' :=
    (σ'.comp (blockHom F b' _ hc')).comp (MulAut.conj π).toMonoidHom
  refine (isoGL_iff _ _).2 (GlobalTheory.T.equiv_of_ne_zero_map_isotypicSumOfCopies _ V V' W W' _ τ' ρ ρ' hi hi' hs (isotypic_conj π (fun g => rfl) hs')
    ⟨T, fun g => (ht _ _ (hπ g)).symm⟩ fun e => hT (congrArg Representation.IntertwiningMap.toLinearMap e))
end GlobalTheory.FinGL.IrrProduct
